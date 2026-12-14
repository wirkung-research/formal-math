-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungStabilizerRankT5.Decoder
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Wirkung.StabilizerRankT5.Rays

theorem c0 : checkRun 0 (chartKeys [] 0) 1 = true := by decide
theorem c1 : checkRun 1 (chartKeys [] 1) 2 = true := by decide
theorem c2 : checkRun 2 (chartKeys [] 2) 3 = true := by decide
theorem c3 : checkRun 3 (chartKeys [] 3) 4 = true := by decide
theorem c4 : checkRun 4 (chartKeys [] 4) 5 = true := by decide
theorem c5 : checkRun 5 (chartKeys [] 5) 6 = true := by decide
theorem c6 : checkRun 6 (chartKeys [] 6) 7 = true := by decide
theorem c7 : checkRun 7 (chartKeys [] 7) 8 = true := by decide
theorem c8 : checkRun 8 (chartKeys [] 8) 9 = true := by decide
theorem c9 : checkRun 9 (chartKeys [] 9) 10 = true := by decide
theorem c10 : checkRun 10 (chartKeys [] 10) 11 = true := by decide
theorem c11 : checkRun 11 (chartKeys [] 11) 12 = true := by decide
theorem c12 : checkRun 12 (chartKeys [] 12) 13 = true := by decide
theorem c13 : checkRun 13 (chartKeys [] 13) 14 = true := by decide
theorem c14 : checkRun 14 (chartKeys [] 14) 15 = true := by decide
theorem c15 : checkRun 15 (chartKeys [] 15) 16 = true := by decide
theorem c16 : checkRun 16 (chartKeys [1] 0) 20 = true := by decide
theorem c17 : checkRun 20 (chartKeys [1] 2) 24 = true := by decide
theorem c18 : checkRun 24 (chartKeys [1] 4) 28 = true := by decide
theorem c19 : checkRun 28 (chartKeys [1] 6) 32 = true := by decide
theorem c20 : checkRun 32 (chartKeys [1] 8) 36 = true := by decide
theorem c21 : checkRun 36 (chartKeys [1] 10) 40 = true := by decide
theorem c22 : checkRun 40 (chartKeys [1] 12) 44 = true := by decide
theorem c23 : checkRun 44 (chartKeys [1] 14) 48 = true := by decide
theorem c24 : checkRun 48 (chartKeys [3] 0) 52 = true := by decide
theorem c25 : checkRun 52 (chartKeys [3] 2) 56 = true := by decide
theorem c26 : checkRun 56 (chartKeys [3] 4) 60 = true := by decide
theorem c27 : checkRun 60 (chartKeys [3] 6) 64 = true := by decide
theorem c28 : checkRun 64 (chartKeys [3] 8) 68 = true := by decide
theorem c29 : checkRun 68 (chartKeys [3] 10) 72 = true := by decide
theorem c30 : checkRun 72 (chartKeys [3] 12) 76 = true := by decide
theorem c31 : checkRun 76 (chartKeys [3] 14) 80 = true := by decide
theorem c32 : checkRun 80 (chartKeys [5] 0) 84 = true := by decide
theorem c33 : checkRun 84 (chartKeys [5] 2) 88 = true := by decide
theorem c34 : checkRun 88 (chartKeys [5] 4) 92 = true := by decide
theorem c35 : checkRun 92 (chartKeys [5] 6) 96 = true := by decide
theorem c36 : checkRun 96 (chartKeys [5] 8) 100 = true := by decide
theorem c37 : checkRun 100 (chartKeys [5] 10) 104 = true := by decide
theorem c38 : checkRun 104 (chartKeys [5] 12) 108 = true := by decide
theorem c39 : checkRun 108 (chartKeys [5] 14) 112 = true := by decide
theorem c40 : checkRun 112 (chartKeys [7] 0) 116 = true := by decide
theorem c41 : checkRun 116 (chartKeys [7] 2) 120 = true := by decide
theorem c42 : checkRun 120 (chartKeys [7] 4) 124 = true := by decide
theorem c43 : checkRun 124 (chartKeys [7] 6) 128 = true := by decide
theorem c44 : checkRun 128 (chartKeys [7] 8) 132 = true := by decide
theorem c45 : checkRun 132 (chartKeys [7] 10) 136 = true := by decide
theorem c46 : checkRun 136 (chartKeys [7] 12) 140 = true := by decide
theorem c47 : checkRun 140 (chartKeys [7] 14) 144 = true := by decide
theorem c48 : checkRun 144 (chartKeys [9] 0) 148 = true := by decide
theorem c49 : checkRun 148 (chartKeys [9] 2) 152 = true := by decide
theorem c50 : checkRun 152 (chartKeys [9] 4) 156 = true := by decide
theorem c51 : checkRun 156 (chartKeys [9] 6) 160 = true := by decide
theorem c52 : checkRun 160 (chartKeys [9] 8) 164 = true := by decide
theorem c53 : checkRun 164 (chartKeys [9] 10) 168 = true := by decide
theorem c54 : checkRun 168 (chartKeys [9] 12) 172 = true := by decide
theorem c55 : checkRun 172 (chartKeys [9] 14) 176 = true := by decide
theorem c56 : checkRun 176 (chartKeys [11] 0) 180 = true := by decide
theorem c57 : checkRun 180 (chartKeys [11] 2) 184 = true := by decide
theorem c58 : checkRun 184 (chartKeys [11] 4) 188 = true := by decide
theorem c59 : checkRun 188 (chartKeys [11] 6) 192 = true := by decide
theorem c60 : checkRun 192 (chartKeys [11] 8) 196 = true := by decide
theorem c61 : checkRun 196 (chartKeys [11] 10) 200 = true := by decide
theorem c62 : checkRun 200 (chartKeys [11] 12) 204 = true := by decide
theorem c63 : checkRun 204 (chartKeys [11] 14) 208 = true := by decide
theorem c64 : checkRun 208 (chartKeys [13] 0) 212 = true := by decide
theorem c65 : checkRun 212 (chartKeys [13] 2) 216 = true := by decide
theorem c66 : checkRun 216 (chartKeys [13] 4) 220 = true := by decide
theorem c67 : checkRun 220 (chartKeys [13] 6) 224 = true := by decide
theorem c68 : checkRun 224 (chartKeys [13] 8) 228 = true := by decide
theorem c69 : checkRun 228 (chartKeys [13] 10) 232 = true := by decide
theorem c70 : checkRun 232 (chartKeys [13] 12) 236 = true := by decide
theorem c71 : checkRun 236 (chartKeys [13] 14) 240 = true := by decide
theorem c72 : checkRun 240 (chartKeys [15] 0) 244 = true := by decide
theorem c73 : checkRun 244 (chartKeys [15] 2) 248 = true := by decide
theorem c74 : checkRun 248 (chartKeys [15] 4) 252 = true := by decide
theorem c75 : checkRun 252 (chartKeys [15] 6) 256 = true := by decide
theorem c76 : checkRun 256 (chartKeys [15] 8) 260 = true := by decide
theorem c77 : checkRun 260 (chartKeys [15] 10) 264 = true := by decide
theorem c78 : checkRun 264 (chartKeys [15] 12) 268 = true := by decide
theorem c79 : checkRun 268 (chartKeys [15] 14) 272 = true := by decide
theorem c80 : checkRun 272 (chartKeys [2] 0) 276 = true := by decide
theorem c81 : checkRun 276 (chartKeys [2] 1) 280 = true := by decide
theorem c82 : checkRun 280 (chartKeys [2] 4) 284 = true := by decide
theorem c83 : checkRun 284 (chartKeys [2] 5) 288 = true := by decide
theorem c84 : checkRun 288 (chartKeys [2] 8) 292 = true := by decide
theorem c85 : checkRun 292 (chartKeys [2] 9) 296 = true := by decide
theorem c86 : checkRun 296 (chartKeys [2] 12) 300 = true := by decide
theorem c87 : checkRun 300 (chartKeys [2] 13) 304 = true := by decide
theorem c88 : checkRun 304 (chartKeys [6] 0) 308 = true := by decide
theorem c89 : checkRun 308 (chartKeys [6] 1) 312 = true := by decide
theorem c90 : checkRun 312 (chartKeys [6] 4) 316 = true := by decide
theorem c91 : checkRun 316 (chartKeys [6] 5) 320 = true := by decide
theorem c92 : checkRun 320 (chartKeys [6] 8) 324 = true := by decide
theorem c93 : checkRun 324 (chartKeys [6] 9) 328 = true := by decide
theorem c94 : checkRun 328 (chartKeys [6] 12) 332 = true := by decide
theorem c95 : checkRun 332 (chartKeys [6] 13) 336 = true := by decide
theorem c96 : checkRun 336 (chartKeys [10] 0) 340 = true := by decide
theorem c97 : checkRun 340 (chartKeys [10] 1) 344 = true := by decide
theorem c98 : checkRun 344 (chartKeys [10] 4) 348 = true := by decide
theorem c99 : checkRun 348 (chartKeys [10] 5) 352 = true := by decide
theorem c100 : checkRun 352 (chartKeys [10] 8) 356 = true := by decide
theorem c101 : checkRun 356 (chartKeys [10] 9) 360 = true := by decide
theorem c102 : checkRun 360 (chartKeys [10] 12) 364 = true := by decide
theorem c103 : checkRun 364 (chartKeys [10] 13) 368 = true := by decide
theorem c104 : checkRun 368 (chartKeys [14] 0) 372 = true := by decide
theorem c105 : checkRun 372 (chartKeys [14] 1) 376 = true := by decide
theorem c106 : checkRun 376 (chartKeys [14] 4) 380 = true := by decide
theorem c107 : checkRun 380 (chartKeys [14] 5) 384 = true := by decide
theorem c108 : checkRun 384 (chartKeys [14] 8) 388 = true := by decide
theorem c109 : checkRun 388 (chartKeys [14] 9) 392 = true := by decide
theorem c110 : checkRun 392 (chartKeys [14] 12) 396 = true := by decide
theorem c111 : checkRun 396 (chartKeys [14] 13) 400 = true := by decide
theorem c112 : checkRun 400 (chartKeys [1, 2] 0) 432 = true := by decide
theorem c113 : checkRun 432 (chartKeys [1, 2] 4) 464 = true := by decide
theorem c114 : checkRun 464 (chartKeys [1, 2] 8) 496 = true := by decide
theorem c115 : checkRun 496 (chartKeys [1, 2] 12) 528 = true := by decide
theorem c116 : checkRun 528 (chartKeys [1, 6] 0) 560 = true := by decide
theorem c117 : checkRun 560 (chartKeys [1, 6] 4) 592 = true := by decide
theorem c118 : checkRun 592 (chartKeys [1, 6] 8) 624 = true := by decide
theorem c119 : checkRun 624 (chartKeys [1, 6] 12) 656 = true := by decide
theorem c120 : checkRun 656 (chartKeys [1, 10] 0) 688 = true := by decide
theorem c121 : checkRun 688 (chartKeys [1, 10] 4) 720 = true := by decide
theorem c122 : checkRun 720 (chartKeys [1, 10] 8) 752 = true := by decide
theorem c123 : checkRun 752 (chartKeys [1, 10] 12) 784 = true := by decide
theorem c124 : checkRun 784 (chartKeys [1, 14] 0) 816 = true := by decide
theorem c125 : checkRun 816 (chartKeys [1, 14] 4) 848 = true := by decide
theorem c126 : checkRun 848 (chartKeys [1, 14] 8) 880 = true := by decide
theorem c127 : checkRun 880 (chartKeys [1, 14] 12) 912 = true := by decide
theorem c128 : checkRun 912 (chartKeys [5, 2] 0) 944 = true := by decide
theorem c129 : checkRun 944 (chartKeys [5, 2] 4) 976 = true := by decide
theorem c130 : checkRun 976 (chartKeys [5, 2] 8) 1008 = true := by decide
theorem c131 : checkRun 1008 (chartKeys [5, 2] 12) 1040 = true := by decide
theorem c132 : checkRun 1040 (chartKeys [5, 6] 0) 1072 = true := by decide
theorem c133 : checkRun 1072 (chartKeys [5, 6] 4) 1104 = true := by decide
theorem c134 : checkRun 1104 (chartKeys [5, 6] 8) 1136 = true := by decide
theorem c135 : checkRun 1136 (chartKeys [5, 6] 12) 1168 = true := by decide
theorem c136 : checkRun 1168 (chartKeys [5, 10] 0) 1200 = true := by decide
theorem c137 : checkRun 1200 (chartKeys [5, 10] 4) 1232 = true := by decide
theorem c138 : checkRun 1232 (chartKeys [5, 10] 8) 1264 = true := by decide
theorem c139 : checkRun 1264 (chartKeys [5, 10] 12) 1296 = true := by decide
theorem c140 : checkRun 1296 (chartKeys [5, 14] 0) 1328 = true := by decide
theorem c141 : checkRun 1328 (chartKeys [5, 14] 4) 1360 = true := by decide
theorem c142 : checkRun 1360 (chartKeys [5, 14] 8) 1392 = true := by decide
theorem c143 : checkRun 1392 (chartKeys [5, 14] 12) 1424 = true := by decide
theorem c144 : checkRun 1424 (chartKeys [9, 2] 0) 1456 = true := by decide
theorem c145 : checkRun 1456 (chartKeys [9, 2] 4) 1488 = true := by decide
theorem c146 : checkRun 1488 (chartKeys [9, 2] 8) 1520 = true := by decide
theorem c147 : checkRun 1520 (chartKeys [9, 2] 12) 1552 = true := by decide
theorem c148 : checkRun 1552 (chartKeys [9, 6] 0) 1584 = true := by decide
theorem c149 : checkRun 1584 (chartKeys [9, 6] 4) 1616 = true := by decide
theorem c150 : checkRun 1616 (chartKeys [9, 6] 8) 1648 = true := by decide
theorem c151 : checkRun 1648 (chartKeys [9, 6] 12) 1680 = true := by decide
theorem c152 : checkRun 1680 (chartKeys [9, 10] 0) 1712 = true := by decide
theorem c153 : checkRun 1712 (chartKeys [9, 10] 4) 1744 = true := by decide
theorem c154 : checkRun 1744 (chartKeys [9, 10] 8) 1776 = true := by decide
theorem c155 : checkRun 1776 (chartKeys [9, 10] 12) 1808 = true := by decide
theorem c156 : checkRun 1808 (chartKeys [9, 14] 0) 1840 = true := by decide
theorem c157 : checkRun 1840 (chartKeys [9, 14] 4) 1872 = true := by decide
theorem c158 : checkRun 1872 (chartKeys [9, 14] 8) 1904 = true := by decide
theorem c159 : checkRun 1904 (chartKeys [9, 14] 12) 1936 = true := by decide
theorem c160 : checkRun 1936 (chartKeys [13, 2] 0) 1968 = true := by decide
theorem c161 : checkRun 1968 (chartKeys [13, 2] 4) 2000 = true := by decide
theorem c162 : checkRun 2000 (chartKeys [13, 2] 8) 2032 = true := by decide
theorem c163 : checkRun 2032 (chartKeys [13, 2] 12) 2064 = true := by decide
theorem c164 : checkRun 2064 (chartKeys [13, 6] 0) 2096 = true := by decide
theorem c165 : checkRun 2096 (chartKeys [13, 6] 4) 2128 = true := by decide
theorem c166 : checkRun 2128 (chartKeys [13, 6] 8) 2160 = true := by decide
theorem c167 : checkRun 2160 (chartKeys [13, 6] 12) 2192 = true := by decide
theorem c168 : checkRun 2192 (chartKeys [13, 10] 0) 2224 = true := by decide
theorem c169 : checkRun 2224 (chartKeys [13, 10] 4) 2256 = true := by decide
theorem c170 : checkRun 2256 (chartKeys [13, 10] 8) 2288 = true := by decide
theorem c171 : checkRun 2288 (chartKeys [13, 10] 12) 2320 = true := by decide
theorem c172 : checkRun 2320 (chartKeys [13, 14] 0) 2352 = true := by decide
theorem c173 : checkRun 2352 (chartKeys [13, 14] 4) 2384 = true := by decide
theorem c174 : checkRun 2384 (chartKeys [13, 14] 8) 2416 = true := by decide
theorem c175 : checkRun 2416 (chartKeys [13, 14] 12) 2448 = true := by decide
theorem c176 : checkRun 2448 (chartKeys [4] 0) 2452 = true := by decide
theorem c177 : checkRun 2452 (chartKeys [4] 1) 2456 = true := by decide
theorem c178 : checkRun 2456 (chartKeys [4] 2) 2460 = true := by decide
theorem c179 : checkRun 2460 (chartKeys [4] 3) 2464 = true := by decide
theorem c180 : checkRun 2464 (chartKeys [4] 8) 2468 = true := by decide
theorem c181 : checkRun 2468 (chartKeys [4] 9) 2472 = true := by decide
theorem c182 : checkRun 2472 (chartKeys [4] 10) 2476 = true := by decide
theorem c183 : checkRun 2476 (chartKeys [4] 11) 2480 = true := by decide
theorem c184 : checkRun 2480 (chartKeys [12] 0) 2484 = true := by decide
theorem c185 : checkRun 2484 (chartKeys [12] 1) 2488 = true := by decide
theorem c186 : checkRun 2488 (chartKeys [12] 2) 2492 = true := by decide
theorem c187 : checkRun 2492 (chartKeys [12] 3) 2496 = true := by decide
theorem c188 : checkRun 2496 (chartKeys [12] 8) 2500 = true := by decide
theorem c189 : checkRun 2500 (chartKeys [12] 9) 2504 = true := by decide
theorem c190 : checkRun 2504 (chartKeys [12] 10) 2508 = true := by decide
theorem c191 : checkRun 2508 (chartKeys [12] 11) 2512 = true := by decide
theorem c192 : checkRun 2512 (chartKeys [1, 4] 0) 2544 = true := by decide
theorem c193 : checkRun 2544 (chartKeys [1, 4] 2) 2576 = true := by decide
theorem c194 : checkRun 2576 (chartKeys [1, 4] 8) 2608 = true := by decide
theorem c195 : checkRun 2608 (chartKeys [1, 4] 10) 2640 = true := by decide
theorem c196 : checkRun 2640 (chartKeys [1, 12] 0) 2672 = true := by decide
theorem c197 : checkRun 2672 (chartKeys [1, 12] 2) 2704 = true := by decide
theorem c198 : checkRun 2704 (chartKeys [1, 12] 8) 2736 = true := by decide
theorem c199 : checkRun 2736 (chartKeys [1, 12] 10) 2768 = true := by decide
theorem c200 : checkRun 2768 (chartKeys [3, 4] 0) 2800 = true := by decide
theorem c201 : checkRun 2800 (chartKeys [3, 4] 2) 2832 = true := by decide
theorem c202 : checkRun 2832 (chartKeys [3, 4] 8) 2864 = true := by decide
theorem c203 : checkRun 2864 (chartKeys [3, 4] 10) 2896 = true := by decide
theorem c204 : checkRun 2896 (chartKeys [3, 12] 0) 2928 = true := by decide
theorem c205 : checkRun 2928 (chartKeys [3, 12] 2) 2960 = true := by decide
theorem c206 : checkRun 2960 (chartKeys [3, 12] 8) 2992 = true := by decide
theorem c207 : checkRun 2992 (chartKeys [3, 12] 10) 3024 = true := by decide
theorem c208 : checkRun 3024 (chartKeys [9, 4] 0) 3056 = true := by decide
theorem c209 : checkRun 3056 (chartKeys [9, 4] 2) 3088 = true := by decide
theorem c210 : checkRun 3088 (chartKeys [9, 4] 8) 3120 = true := by decide
theorem c211 : checkRun 3120 (chartKeys [9, 4] 10) 3152 = true := by decide
theorem c212 : checkRun 3152 (chartKeys [9, 12] 0) 3184 = true := by decide
theorem c213 : checkRun 3184 (chartKeys [9, 12] 2) 3216 = true := by decide
theorem c214 : checkRun 3216 (chartKeys [9, 12] 8) 3248 = true := by decide
theorem c215 : checkRun 3248 (chartKeys [9, 12] 10) 3280 = true := by decide
theorem c216 : checkRun 3280 (chartKeys [11, 4] 0) 3312 = true := by decide
theorem c217 : checkRun 3312 (chartKeys [11, 4] 2) 3344 = true := by decide
theorem c218 : checkRun 3344 (chartKeys [11, 4] 8) 3376 = true := by decide
theorem c219 : checkRun 3376 (chartKeys [11, 4] 10) 3408 = true := by decide
theorem c220 : checkRun 3408 (chartKeys [11, 12] 0) 3440 = true := by decide
theorem c221 : checkRun 3440 (chartKeys [11, 12] 2) 3472 = true := by decide
theorem c222 : checkRun 3472 (chartKeys [11, 12] 8) 3504 = true := by decide
theorem c223 : checkRun 3504 (chartKeys [11, 12] 10) 3536 = true := by decide
theorem c224 : checkRun 3536 (chartKeys [2, 4] 0) 3568 = true := by decide
theorem c225 : checkRun 3568 (chartKeys [2, 4] 1) 3600 = true := by decide
theorem c226 : checkRun 3600 (chartKeys [2, 4] 8) 3632 = true := by decide
theorem c227 : checkRun 3632 (chartKeys [2, 4] 9) 3664 = true := by decide
theorem c228 : checkRun 3664 (chartKeys [2, 12] 0) 3696 = true := by decide
theorem c229 : checkRun 3696 (chartKeys [2, 12] 1) 3728 = true := by decide
theorem c230 : checkRun 3728 (chartKeys [2, 12] 8) 3760 = true := by decide
theorem c231 : checkRun 3760 (chartKeys [2, 12] 9) 3792 = true := by decide
theorem c232 : checkRun 3792 (chartKeys [10, 4] 0) 3824 = true := by decide
theorem c233 : checkRun 3824 (chartKeys [10, 4] 1) 3856 = true := by decide
theorem c234 : checkRun 3856 (chartKeys [10, 4] 8) 3888 = true := by decide
theorem c235 : checkRun 3888 (chartKeys [10, 4] 9) 3920 = true := by decide
theorem c236 : checkRun 3920 (chartKeys [10, 12] 0) 3952 = true := by decide
theorem c237 : checkRun 3952 (chartKeys [10, 12] 1) 3984 = true := by decide
theorem c238 : checkRun 3984 (chartKeys [10, 12] 8) 4016 = true := by decide
theorem c239 : checkRun 4016 (chartKeys [10, 12] 9) 4048 = true := by decide
theorem c240 : checkRun 4048 (chartKeys [1, 2, 4] 0) 4560 = true := by decide
theorem c241 : checkRun 4560 (chartKeys [1, 2, 4] 8) 5072 = true := by decide
theorem c242 : checkRun 5072 (chartKeys [1, 2, 12] 0) 5584 = true := by decide
theorem c243 : checkRun 5584 (chartKeys [1, 2, 12] 8) 6096 = true := by decide
theorem c244 : checkRun 6096 (chartKeys [1, 10, 4] 0) 6608 = true := by decide
theorem c245 : checkRun 6608 (chartKeys [1, 10, 4] 8) 7120 = true := by decide
theorem c246 : checkRun 7120 (chartKeys [1, 10, 12] 0) 7632 = true := by decide
theorem c247 : checkRun 7632 (chartKeys [1, 10, 12] 8) 8144 = true := by decide
theorem c248 : checkRun 8144 (chartKeys [9, 2, 4] 0) 8656 = true := by decide
theorem c249 : checkRun 8656 (chartKeys [9, 2, 4] 8) 9168 = true := by decide
theorem c250 : checkRun 9168 (chartKeys [9, 2, 12] 0) 9680 = true := by decide
theorem c251 : checkRun 9680 (chartKeys [9, 2, 12] 8) 10192 = true := by decide
theorem c252 : checkRun 10192 (chartKeys [9, 10, 4] 0) 10704 = true := by decide
theorem c253 : checkRun 10704 (chartKeys [9, 10, 4] 8) 11216 = true := by decide
theorem c254 : checkRun 11216 (chartKeys [9, 10, 12] 0) 11728 = true := by decide
theorem c255 : checkRun 11728 (chartKeys [9, 10, 12] 8) 12240 = true := by decide

end Wirkung.StabilizerRankT5.Rays
