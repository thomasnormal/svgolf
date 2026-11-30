"""The site's pages of an exploration task (site/explorepage.py): an offline build, then what the pages say.

    python3 -m unittest discover -s svgolf/tests/site      (from the lean-surfaces root)

An exploration task has no statement: its entries are UNPROVED and its score is COMPOSED. The tests hold the site to
that: the task page and the home page's card say so, the board is not a leaderboard, and nothing of the task is among
the ranked tasks' data, the latest records or the machine-readable boards. Since 2026-11-30 the page has a ranked task
page's layout (the Score card first), the differences listed with their reasons (explorepage.DIFFERENCES).
"""
import contextlib
import html
import importlib.util
import io
import json
import os
import re
import sys
import tempfile
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
SITE = os.path.join(SVGOLF, "site")


def load_build():
    sys.path.insert(0, SITE)
    spec = importlib.util.spec_from_file_location("svgolf_site_build_explore", os.path.join(SITE, "build.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


build = load_build()
xb = build.lbx


def text_of(page_html):
    """A page's visible text, whitespace squeezed."""
    body = re.sub(r"<(script|style)\b.*?</\1>", " ", page_html, flags=re.S)
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", body)).split())


class ExplorePages(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        out = os.path.join(cls.tmp.name, "site")
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            rc = build.main(["--offline", "--out", out])
        if rc != 0:
            raise AssertionError(f"build.py --offline exited {rc}")
        cls.out = out
        cls.config = build.load_config()
        cls.tasks = [t for t, how in cls.config["explore_tasks"].items() if how == "listed"]

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def read(self, rel, binary=False):
        with open(os.path.join(self.out, rel), "rb" if binary else "r", **({} if binary else {"encoding": "utf-8"})) as fh:
            return fh.read()

    def test_gemm_is_an_exploration_task_and_not_a_ranked_one(self):
        self.assertEqual(self.tasks, ["gemm"])
        self.assertNotIn("gemm", self.config["tasks"])
        self.assertEqual(xb.task_names(), ["gemm"])

    def test_the_task_page_says_unproved_and_composed(self):
        for t in self.tasks:
            page = self.read(f"explore/{t}/index.html")
            text = text_of(page)
            with self.subTest(task=t):
                self.assertIn("exploration: unproved entries", text)
                self.assertIn("Exploration board", text)
                self.assertIn("unproved · composed · by score", text)
                self.assertIn("Not a leaderboard: no entry here has a proof.", text)
                self.assertIn("no wires, no clock tree", text)
                self.assertIn("which a wrong design can pass too", text)
                self.assertIn("The cycles per job were measured by running the scored job with identity weights", text)
                # the limits and the first entries' standing are sections the page shows open, and the foot links them
                self.assertIn('href="#what-the-check-does-not-show"', page)
                self.assertRegex(page, r'<section id="what-the-check-does-not-show"><h3>')
                self.assertRegex(page, r'<section id="the-first-entries"><h3>')
                self.assertIn("No entry of this task is proved.", text)
                self.assertIn("As arithmetic on the board's figures, not a measurement", text)
                self.assertIn("none yet: every entry is unproved", text)
                self.assertIn("What a proof will have to show", text)
                # none of the words that would claim a proof: no record, no leaderboard card, no route to submit one
                # (since 2026-11-30 the page has a ranked page's layout and its numbers box, Under par included)
                for word in ("Leaderboard", "Record", "record holder", "How to submit", "kernel-checked proof of the "
                             "statement, recorded"):
                    self.assertNotIn(word, text)
                self.assertNotIn('id="leaderboard"', page)
                self.assertIn('id="board"', page)
                self.assertIn('id="scoring"', page)

    def test_the_board_lists_the_boards_entries_by_score_with_par_marked(self):
        for t in self.tasks:
            board = xb.load(t)
            page = self.read(f"explore/{t}/index.html")
            m = re.search(r'<section class="card[^"]*" id="board">(.*?)</section>', page, re.S)
            self.assertIsNotNone(m)
            rows = re.findall(r"<tr[^>]*>(.*?)</tr>", m.group(1), re.S)[1:]
            order = [e["name"] for e in xb.ordered(board)]
            self.assertEqual(len(rows), len(order))
            self.assertGreaterEqual(len(order), 1)
            for row, name in zip(rows, order):
                e = next(x for x in board["entries"] if x["name"] == name)
                cells = [text_of(c) for c in re.findall(r"<td[^>]*>(.*?)</td>", row, re.S)]
                with self.subTest(entry=name):
                    self.assertTrue(cells[0].startswith(name), cells[0])
                    self.assertEqual("par" in cells[0].split(), bool(e.get("par")))
                    self.assertEqual(cells[1], f"{xb.mm2ms(e):.2f}")
                    self.assertEqual(cells[3], f"{e['score']['area_um2'] / 1e6:.3f}")
                    self.assertEqual(int(re.sub(r"\D", "", cells[4])), e["score"]["cycles"])
                    self.assertEqual(e["score"]["cycles_measured"], e["score"]["cycles"])
                    self.assertEqual(int(re.sub(r"\D", "", cells[5])), e["score"]["period_ps"])
            par = xb.par_entry(board)
            self.assertIsNotNone(par)
            par_row = next(r for r, n in zip(rows, order) if n == par["name"])
            self.assertEqual(text_of(re.findall(r"<td[^>]*>(.*?)</td>", par_row, re.S)[2]), "1.000")

    def test_the_task_page_opens_with_the_score_card_of_its_entries(self):
        """Decided 2026-11-30 (the owner: the exploration page "should show a plot at the top, like the other tasks"):
        under the head, where a ranked task's page has it, the Score card drawn through the ranked card's own code path
        (build.py `score_slot`, svgplot.score_chart): the score of each entry by the date it entered the board
        (leaderboard/explore/entered.json), on a log and a linear axis with the switch in the card's head, the best
        score so far, par's dashed line and par's ring, every entry a mark linked to its page (else its design file)
        with its date and score in the tooltip; "lower is better" on the y axis; the exploration's words (the card's
        head says unproved and composed, par's margin note "unproved", the caption links what the check does not
        show); the board's unit, mm²·ms per job."""
        for t in self.tasks:
            board = xb.load(t)
            dates = xb.entered(t)
            page = self.read(f"explore/{t}/index.html")
            m = re.search(r'<section class="card[^"]*" id="score">(.*?)</section>', page, re.S)
            with self.subTest(task=t):
                self.assertIsNotNone(m)
                card = m.group(1)
                self.assertLess(page.index('id="numbers"'), page.index('id="score"'))
                self.assertLess(page.index('id="score"'), page.index('id="board"'))
                self.assertNotIn('id="plot"', page)                            # no card a ranked page has not
                text = text_of(card)
                self.assertTrue(text.startswith("Score"), text[:40])
                self.assertIn("unproved · composed · area × time per job · mm²·ms · lower is better", text)
                self.assertIn('data-scale-toggle hidden', card)                     # the ranked card's switch
                self.assertIn('<div class="chart-slot" id="over-time" data-hook="score-chart">', card)
                self.assertIn("every entry is UNPROVED", text)
                self.assertIn("It is a COMPOSED score", text)
                self.assertIn("What the score, Par, Best entry and Under par mean", text)
                self.assertIn('<details class="note" id="score-terms"><summary>', card)
                self.assertIn('<p id="score-terms-text">', card)
                self.assertIn('href="#what-the-check-does-not-show"', card)
                self.assertIn('href="#scoring"', card)
                self.assertIn("entry (unproved)", text)
                self.assertIn("par, the plain design (unproved)", text)
                self.assertIn("the best score so far", text)
                variants = re.findall(r'<div class="chart-variant" data-scale="(\w+)" data-size="(\w+)"([^>]*)>', card)
                self.assertEqual(sorted((s, z, "hidden" in rest) for s, z, rest in variants),
                                 [("linear", "compact", True), ("linear", "wide", True), ("log", "compact", False),
                                  ("log", "wide", False)])                         # it opens on the log axis
                svgs = re.findall(r'<svg class="chart[^"]*".*?</svg>', card, re.S)
                self.assertEqual(len(svgs), 4)
                for svg in svgs:
                    self.assertIn("score (mm²·ms per job)", svg)
                    self.assertIn("· lower is better</text>", svg)
                    self.assertIn(">date entered</text>", svg)
                    self.assertIn('class="par-line"', svg)
                    self.assertIn('class="frontier"', svg)
                wide = svgs[[i for i, (s, z, _) in enumerate(variants) if (s, z) == ("log", "wide")][0]]
                par = xb.par_entry(board)
                self.assertIn(f"{xb.mm2ms(par):.2f} · unproved</text>", wide)       # par's margin note
                marks = re.findall(r'<a href="([^"]+)" aria-label="[^"]*"><g class="mark([^"]*)" data-kind="(\w+)" '
                                   r'data-entry="([^"]+)"[^>]*data-tip="([^"]*)"', wide)
                self.assertEqual(sorted(x[3] for x in marks), sorted(e["name"] for e in board["entries"]))
                best = xb.ordered(board)[0]["name"]
                for href, cls, kind, name, tip in marks:
                    e = next(x for x in board["entries"] if x["name"] == name)
                    tip = html.unescape(tip)
                    with self.subTest(entry=name):
                        self.assertEqual(kind, "reference" if e.get("par") else "record")
                        self.assertEqual(href, f"entries/{name}.html" if "player" in e else f"entries/{name}.sv")
                        if re.match(r"\d+ entries at this point\n", tip):       # set side by side: one tooltip
                            self.assertIn(f"{e['title']} · {name} · {xb.mm2ms(e):.2f}", tip)
                            continue
                        self.assertIn(f" · {dates[name]}", tip)
                        self.assertIn(f"Score: {xb.mm2ms(e):.2f} mm²·ms per job", tip)
                        self.assertEqual(f"entry by {e.get('player')}" in tip, "player" in e)
                        if name == best:
                            self.assertIn("best", cls.split())                     # the last new best: the large dot

    def test_the_page_has_a_ranked_task_pages_layout(self):
        """Decided 2026-11-30 (the owner: "I just wanted the task to look the same as all the other tasks"): the page is
        a ranked task page's (build.py `task_page`), card for card, where the data allows: the head with the badges and
        the numbers box (Par, Best entry in Record's place, Under par; each label a link to the Score card's
        definitions), the Score card, then two columns, "This task" on the left and the board, At a glance and Files
        on the right, the board a ranked board's list (page.board: rows by score, par's row, the first row marked when
        it beats par) with every column folded under it. What differs is explorepage.DIFFERENCES, each with its reason;
        the cards it says the page has not are not there."""
        import explorepage
        ranked = self.read("tasks/mul/index.html")

        def outline(page_html):
            """The cards before the two columns (their ids), and each column's cards (their titles or labels)."""
            body = page_html[page_html.index('<header class="page-head">'):]
            split = body.index('<div class="split">')
            before = [i for i in re.findall(r'<(?:section|article) class="card[^"]*" id="([\w-]+)"', body[:split])
                      if not i.endswith("-asap7pnr")]
            cols = body[split:].split('<div class="col">')[1:3]
            heads = re.compile(r'<(?:section|article|div) class="card[^"]*"[^>]*>\s*<div class="card-head"><div>'
                               r'(?:<h2 class="card-title">|<p class="label[^"]*">)([^<]*)<')
            return before, [heads.findall(c) for c in cols]
        for t in self.tasks:
            page = self.read(f"explore/{t}/index.html")
            with self.subTest(task=t):
                mine, cols = outline(page)
                theirs, ranked_cols = outline(ranked)
                self.assertEqual(mine, ["score"])                                  # the head, then the Score card
                self.assertEqual(theirs[:1], ["score"])
                self.assertEqual(cols, [["This task"], ["Exploration board", "At a glance", "Files"]])
                self.assertEqual(ranked_cols[0][:1], ["This task"])
                self.assertEqual([x for x in ranked_cols[1] if x != "Leaderboard"][:2], ["At a glance", "Files"])
                head = page[page.index('<section id="numbers">'):page.index("</section>", page.index('id="numbers"'))]
                self.assertEqual(re.findall(r"<dt>(.*?)</dt>", head),
                                 [f'<a href="#score-terms-text">{x}</a>' for x in ("Par", "Best entry", "Under par")])
                board = re.search(r'<section class="card[^"]*" id="board">(.*?)</section>', page, re.S).group(1)
                rows = re.findall(r'<li(?: class="(lead|par)")?><span class="board-rank">', board)
                entries = xb.ordered(xb.load(t))
                self.assertEqual(len(rows), len(entries))
                self.assertEqual(rows.count("par"), 1)
                self.assertEqual(rows[0], "lead")                                  # the best entry beats par
                self.assertIn("every column: score, × par, area, cycles per job, period", text_of(board))
                for card_id in ("submit", "explore", "baselines", "leaderboard", "plot"):  # DIFFERENCES: none of them
                    self.assertNotIn(f'id="{card_id}"', page)
                self.assertEqual(len(explorepage.DIFFERENCES), 9)
                for what, why in explorepage.DIFFERENCES:
                    self.assertTrue(what and why)

    def test_a_dated_notice_stands_above_the_board(self):
        """content/tasks/<t>.json `notice` (2026-11-30): drawn by page.notice under the Score card, before the two
        columns, so above the board (and above the task text on a phone); the task text no longer opens with it."""
        import explorepage
        page = self.read("explore/gemm/index.html")
        with open(os.path.join(SITE, "content", "tasks", "gemm.json"), encoding="utf-8") as fh:
            n = json.load(fh)["notice"]
        self.assertEqual(page.count('<aside class="notice" id="notice" role="note">'), 1)
        at = page.index('id="notice"')
        self.assertLess(page.index('id="score"'), at)
        self.assertLess(at, page.index('<div class="split">'))
        self.assertLess(at, page.index('id="board"'))
        note = re.search(r'<aside class="notice"[^>]*>(.*?)</aside>', page, re.S).group(1)
        self.assertIn(f'<strong>{n["title"]} (<time datetime="{n["date"]}">{n["date"]}</time>).</strong>', note)
        self.assertIn(text_of(n["text"])[:60], text_of(note))
        task = re.search(r'<article class="card[^"]*" id="task">(.*?)</article>', page, re.S).group(1)
        self.assertNotIn(n["title"], task)
        t = explorepage.ExploreTask("gemm", {}, {"notice": {"title": "T", "date": "30 Nov"}}, {"entries": []})
        with self.assertRaises(build.BuildError):
            explorepage.notice_html(t, build.BuildError)
        self.assertEqual(explorepage.notice_html(explorepage.ExploreTask("gemm", {}, {}, {"entries": []}),
                                                 build.BuildError), "")

    def test_the_figures_under_the_statement_are_a_ranked_pages(self):
        """The same hook as a ranked task page's (build.py `task_figures_html`, content/tasks/<t>.json `figures`,
        2026-11-30): gemm's page shows the machine its entries build on, drawn from the entry fip's design with
        nothing marked, under the README's opening and numbered, its caption's last line generated (the size drawn
        against the scoring point, the design file, how figures are made); a figure of no entry fails the build."""
        page = self.read("explore/gemm/index.html")
        task = re.search(r'<article class="card[^"]*" id="task">(.*?)</article>', page, re.S).group(1)
        figures = re.findall(r'<figure class="wfig" id="task-figure-(\d+)">(.*?)</figure>', task, re.S)
        self.assertEqual([k for k, _ in figures], ["1"])
        fig = figures[0][1]
        self.assertLess(task.index('id="task-figure-1"'), task.index('id="the-first-entries"'))
        self.assertIn('<span class="wfig-n">Figure 1.</span> The inner-product machine of the entry', fig)
        self.assertIn("Drawn at the scoring size, LGE = 7, LAT = 32. Figure by the maintainers, generated from "
                      "<code>fip.sv</code>", fig)
        self.assertIn('href="../../rules.html#figures-in-a-writeup"', fig)
        self.assertNotIn("b-hot", fig)                                     # nothing marked
        self.assertNotIn("Accent:", fig)
        ranked = self.read("tasks/mul/index.html")
        self.assertIn('<figure class="wfig" id="task-figure-1">', ranked)  # the same block on a ranked page
        site = mock.Mock()
        site.content.return_value = {"figures": [{"name": "mul-array", "alt": "a", "caption": "c"}]}
        task_ = mock.Mock()
        task_.name = "gemm"
        with self.assertRaisesRegex(build.BuildError, "is no figure drawn from a design of gemm"):
            build.task_figures_html(site, task_, "explore/gemm/index.html", designs={})

    def test_a_task_with_no_entry_has_no_score_card(self):
        import explorepage
        t = explorepage.ExploreTask("gemm", {}, {}, {"task": "gemm", "entries": []})
        link = lambda here, to: to                                     # noqa: E731
        self.assertEqual(explorepage.score_card_html(xb, t, "explore/gemm/index.html", link, {}, None), "")
        self.assertEqual(explorepage.numbers_html(xb, t), "")
        self.assertEqual(explorepage.board_html(xb, t, "explore/gemm/index.html", link), "<p>No entry yet.</p>")

    def test_the_entries_files_are_offered_byte_for_byte(self):
        for t in self.tasks:
            for e in xb.load(t)["entries"]:
                for key, ext in (("sv", ".sv"), ("declare", ".json")):
                    with open(os.path.join(SVGOLF, e[key]), "rb") as fh:
                        self.assertEqual(self.read(f"explore/{t}/entries/{e['name']}{ext}", binary=True), fh.read())
            for rel in ("task.json", "oracle.py", "env/tb.sv"):
                with open(os.path.join(SVGOLF, "tasks", t, rel), "rb") as fh:
                    self.assertEqual(self.read(f"explore/{t}/{rel}", binary=True), fh.read())

    def test_a_players_entry_shows_its_player_and_its_writeup_on_a_page_of_its_own(self):
        for t in self.tasks:
            board = xb.load(t)
            index = self.read(f"explore/{t}/index.html")
            for e in board["entries"]:
                path = os.path.join(self.out, "explore", t, "entries", f"{e['name']}.html")
                with self.subTest(entry=e["name"]):
                    if "player" not in e:
                        self.assertFalse(os.path.exists(path))         # the maintainers' entries: no page, no player
                        continue
                    self.assertIn(f'href="entries/{e["name"]}.html"', index)
                    self.assertIn(f"by {e['player']}", text_of(index))
                    page = self.read(f"explore/{t}/entries/{e['name']}.html")
                    text = text_of(page)
                    with open(xb.writeup_path(t, e["name"]), encoding="utf-8") as fh:
                        title = build.lb.writeup_title(fh.read())
                    self.assertIn(title, text)
                    self.assertIn('class="writeup-body"', page)
                    self.assertIn("exploration: unproved entries", text)
                    self.assertIn(f"player {e['player']}", text)
                    self.assertIn("assisted by " + "; ".join(e["assisted_by"]), text)
                    self.assertIn(f"{xb.mm2ms(e):.2f}", text)
                    self.assertIn("none: the entry is unproved", text)
                    self.assertIn(f'href="{e["name"]}.sv"', page)

    def test_the_home_page_lists_it_in_a_block_of_its_own(self):
        home = self.read("index.html")
        ranked = re.findall(r'<li class="task-card">(.*?)</li>', home, re.S)
        cards = re.findall(r'<li class="task-card explore-card">(.*?)</li>', home, re.S)
        self.assertEqual(len(cards), len(self.tasks))
        block = home[home.index('id="exploration"'):]
        self.assertLess(home.index('<ul class="task-cards">'), home.index('id="exploration"'))    # under the ranked cards
        self.assertIn("nothing here is proved", text_of(block[:block.index("</ul>")]))
        for t in self.tasks:
            self.assertFalse(any(f"/{t}/index.html" in c for c in ranked))                   # not among the ranked cards
            mine = [c for c in cards if f'href="explore/{t}/index.html"' in c]
            self.assertEqual(len(mine), 1)
            text = text_of(mine[0])
            self.assertIn("exploration", text)
            self.assertIn("exploration: unproved entries", text)
            for word in ("Par", "Best entry", "Under par"):              # a ranked card's three (2026-11-30), with
                self.assertIn(f">{word}<", mine[0])                       # Best entry in Record's place
            self.assertNotIn(">Record<", mine[0])

    def test_nothing_of_it_is_in_the_ranked_data_or_the_latest_records(self):
        summary = json.loads(self.read("data/site.json"))
        self.assertNotIn("gemm", [x["name"] for x in summary["tasks"]])
        self.assertFalse(os.path.exists(os.path.join(self.out, "data", "tasks", "gemm.json")))
        self.assertNotIn("gemm", self.read("latest.html"))
        self.assertFalse(os.path.exists(os.path.join(self.out, "tasks", "gemm")))           # no page among the tasks' pages

    def test_a_board_whose_file_changed_fails_the_build(self):
        site = build.Site(build.load_config())
        import explorepage
        real = xb.problems
        try:
            xb.problems = lambda name: [f"{name}: entry par: x.sv is not the file the entry was checked on"]
            with self.assertRaises(build.BuildError) as cm:
                explorepage.collect(site, xb, ["gemm"], os.path.join(SVGOLF, "tasks"), {"gemm": "listed"},
                                    build.BuildError)
            self.assertIn("exploration board", str(cm.exception))
        finally:
            xb.problems = real


if __name__ == "__main__":
    unittest.main()
