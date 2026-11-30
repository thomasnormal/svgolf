// The KaTeX side of site/texmath.py (svGolf's own code; KaTeX itself is site/vendor/katex/katex.min.js, vendored).
//
//     node site/texmath.cjs        (started by texmath.py, once per Python process; nothing else runs it)
//
// It reads one JSON request per line on stdin, {"tex": "...", "display": true|false}, and answers each with one JSON
// line on stdout: {"html": "..."} (KaTeX's HTML and MathML) or {"error": "..."} (KaTeX's message, or the rule below
// that the formula breaks). Its first line, before any request, is {"version": "<KaTeX's version>"}. It stops at the
// end of its input. Nothing is read from the network or the disk but katex.min.js, which runs in a context of its own
// (no require, no process, no file system: KaTeX's renderToString needs none of them).
//
// The settings (texmath.py's docstring says why each): HTML and MathML; a formula that does not parse throws
// (throwOnError) and so does LaTeX-incompatible input (strict "error"); no command that needs trust (\href, \url,
// \includegraphics, \htmlClass, \htmlId, \htmlStyle, \htmlData): KaTeX would show such a command as red text, so the
// trust function records it and the formula is refused; at most MAX_EXPAND macro expansions; a size written in the
// formula (\rule, \kern, ...) at most MAX_SIZE em.
"use strict";
const fs = require("fs");
const path = require("path");
const readline = require("readline");
const vm = require("vm");

const MAX_EXPAND = 200;
const MAX_SIZE = 10;

const file = path.join(__dirname, "vendor", "katex", "katex.min.js");
const sandbox = { module: { exports: {} } };
sandbox.exports = sandbox.module.exports;
vm.runInNewContext(fs.readFileSync(file, "utf8"), sandbox, { filename: file });
const katex = sandbox.module.exports;

function render(tex, display) {
  const untrusted = [];
  const html = katex.renderToString(tex, {
    displayMode: display,
    output: "htmlAndMathml",
    throwOnError: true,
    strict: "error",
    trust: (context) => { untrusted.push(context.command); return false; },
    maxExpand: MAX_EXPAND,
    maxSize: MAX_SIZE,
  });
  if (untrusted.length) {
    throw new Error(`${untrusted[0]} is not allowed in a formula (no links, pictures or HTML)`);
  }
  return html;
}

function answer(obj) {
  process.stdout.write(JSON.stringify(obj) + "\n");
}

answer({ version: katex.version });
readline.createInterface({ input: process.stdin, crlfDelay: Infinity, terminal: false }).on("line", (line) => {
  let req;
  try {
    req = JSON.parse(line);
  } catch (e) {
    answer({ error: "internal: a request that is not JSON" });
    return;
  }
  try {
    answer({ html: render(String(req.tex), req.display === true) });
  } catch (e) {
    answer({ error: String(e && e.message ? e.message : e) });
  }
});
