# Squeeze — adaptive palette + optimal-parse DEFLATE

[![png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/TUHIN729/png-squeeze-01-run-20261127/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/TUHIN729/png-squeeze-01-run-20261127/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

Entry for the make.fun bounty **png-squeeze-01-run-20261127** —
*Squeeze screenshots into the smallest PNG, 27 November 2026*.

A Node program that losslessly squeezes 1280×720 RGBA screenshots into the
smallest possible PNG, pixel-exact. It reads `/input/<id>/image.png` and
writes `/output/<id>/image.png` for the 8 instances `i001`…`i008`.

## How it works

1. **Decode** the stored input PNG (colour type 6, unfiltered rows).
2. **Pick the smallest exact representation** per image:
   grey (type 0), palette (type 3 + `tRNS`, at most 256 unique colours,
   preserving every transparent pixel's colour), grey+alpha (type 4),
   RGB (type 2) or RGBA (type 6).
3. **Choose the row filters** from five candidates — one fixed filter for
   the whole image (None / Sub) or per-row picks by entropy — ranked by
   the compressor's own optimal-parse cost on three 60-row blocks spread
   across the image (top, middle, bottom). A single fixed filter often
   wins: it keeps filtered bytes consistent across rows, which the LZ77
   stage then exploits with long cross-row matches.
4. **Compress** with a hand-written zopfli-style optimal-parsing DEFLATE
   encoder: LZ77 hash chains (fixed 128-probe budget), a
   dynamic-programming parse, two cost-model iterations (fixed Huffman,
   then dynamic Huffman), length-limited Huffman codes via package-merge,
   one dynamic block per 256 KiB chunk, wrapped as a zlib stream.
   Output PNGs contain only `IHDR`, `PLTE`, `tRNS`, `IDAT`, `IEND` with
   correct CRCs.

Everything is deterministic — no clock, no randomness, every budget is a
fixed count — so the same input always yields byte-identical output.

## Run locally

```sh
MAKEFUN_INPUT_DIR=./test/input MAKEFUN_OUTPUT_DIR=./test/output node main.ts
```

Without the environment variables it uses `/input` and `/output`, as the
checker does (`node /bot/main.ts`). Node 22+, no dependencies, no network.
The whole set of 8 images runs in ~34 s on one CPU (limit 60 s).

## Licence

MIT — see `LICENSE`.
