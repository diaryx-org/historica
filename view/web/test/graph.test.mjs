// `../../tests/lanes.json` is graphs and the lanes each takes, which
// historica-view's own layout (`../../src/lanes.rs`) is tested against too.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { layout } from "../src/graph.ts";

const cases = JSON.parse(readFileSync(new URL("../../tests/lanes.json", import.meta.url), "utf8"));

for (const { name, rows, lanes } of cases) {
  test(name, () => assert.deepEqual(layout(rows), lanes));
}
