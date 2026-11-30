// site/charts.js's tooltip placement (`tipTop`), outside a browser (no DOM): above the mark when the tooltip fits
// there whole; else below it when it fits there; else as low as the chart's box holds it whole (the box hides what
// overflows it: 2026-11-30, a tall tooltip of a mark low in a phone's drawing was cut off below); at the box's top
// when it is taller than the box.
//     node tests/site/chartsjs_tip_check.js site/charts.js        (tests/site/test_chartsjs_tip.py runs it when node is installed)
// The script is loaded with a stub document that is still "loading", so nothing is wired; its function is reached
// through one line added before its closing `})();` (as chartsjs_sizes_check.js reaches its functions).
const fs = require("fs");
const src = fs.readFileSync(process.argv[2], "utf8");
const end = src.lastIndexOf("})();");
const code = src.slice(0, end) + "globalThis.__charts = { tipTop };\n" + src.slice(end);
globalThis.document = { readyState: "loading", addEventListener() {} };
new Function(code)();
const tipTop = globalThis.__charts.tipTop;
let fails = 0, oks = 0;
function ok(c, msg) { if (!c) { fails++; console.log("FAIL " + msg); } else { oks++; } }
function whole(top, tipH, boxH) { return top >= 0 && top + tipH <= boxH; }

// room above: above the mark, 2 px clear of it (as before)
ok(tipTop(200, 24, 100, 400) === 98, "room above: above the mark: " + tipTop(200, 24, 100, 400));
// a mark near the top: below it
ok(tipTop(20, 24, 100, 400) === 46, "room below only: below the mark: " + tipTop(20, 24, 100, 400));
// a tall tooltip of a mark low in a phone's drawing (the exploration page's best entry: a four-line heading): no room
// above or below, so it sits as low as the box holds it whole, over the mark; never cut off by the box
let top = tipTop(250, 24, 250, 315);
ok(top === 65 && whole(top, 250, 315), "no room either side: whole in the box, bottom-aligned: " + top);
// the same mark with a short tooltip: above it, as before
ok(tipTop(250, 24, 120, 315) === 128, "a short tooltip of the same mark: above: " + tipTop(250, 24, 120, 315));
// a tooltip taller than the box: at its top
ok(tipTop(100, 24, 500, 315) === 0, "taller than the box: at its top: " + tipTop(100, 24, 500, 315));
// every placement on a grid of marks, tooltips and boxes stays whole in the box whenever it can
for (const boxH of [200, 315, 430]) {
  for (let y = 0; y < boxH; y += 7) {
    for (const tipH of [40, 120, 250]) {
      const t = tipTop(y, 24, tipH, boxH);
      if (tipH <= boxH) { ok(whole(t, tipH, boxH), `whole: y=${y} tipH=${tipH} boxH=${boxH} -> ${t}`); }
      if (y - tipH - 2 >= 0) { ok(t === y - tipH - 2, `above when it fits: y=${y} tipH=${tipH} boxH=${boxH} -> ${t}`); }
    }
  }
}
console.log(`chartsjs_tip_check: ${oks} ok, ${fails} failed`);
process.exit(fails ? 1 : 0);
