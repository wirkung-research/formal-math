-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungStabilizerRankT5.Decoder
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Wirkung.StabilizerRankT5.Rays

theorem c256 : checkRun 12240 (chartKeys [8] 0) 12244 = true := by decide
theorem c257 : checkRun 12244 (chartKeys [8] 1) 12248 = true := by decide
theorem c258 : checkRun 12248 (chartKeys [8] 2) 12252 = true := by decide
theorem c259 : checkRun 12252 (chartKeys [8] 3) 12256 = true := by decide
theorem c260 : checkRun 12256 (chartKeys [8] 4) 12260 = true := by decide
theorem c261 : checkRun 12260 (chartKeys [8] 5) 12264 = true := by decide
theorem c262 : checkRun 12264 (chartKeys [8] 6) 12268 = true := by decide
theorem c263 : checkRun 12268 (chartKeys [8] 7) 12272 = true := by decide
theorem c264 : checkRun 12272 (chartKeys [1, 8] 0) 12304 = true := by decide
theorem c265 : checkRun 12304 (chartKeys [1, 8] 2) 12336 = true := by decide
theorem c266 : checkRun 12336 (chartKeys [1, 8] 4) 12368 = true := by decide
theorem c267 : checkRun 12368 (chartKeys [1, 8] 6) 12400 = true := by decide
theorem c268 : checkRun 12400 (chartKeys [3, 8] 0) 12432 = true := by decide
theorem c269 : checkRun 12432 (chartKeys [3, 8] 2) 12464 = true := by decide
theorem c270 : checkRun 12464 (chartKeys [3, 8] 4) 12496 = true := by decide
theorem c271 : checkRun 12496 (chartKeys [3, 8] 6) 12528 = true := by decide
theorem c272 : checkRun 12528 (chartKeys [5, 8] 0) 12560 = true := by decide
theorem c273 : checkRun 12560 (chartKeys [5, 8] 2) 12592 = true := by decide
theorem c274 : checkRun 12592 (chartKeys [5, 8] 4) 12624 = true := by decide
theorem c275 : checkRun 12624 (chartKeys [5, 8] 6) 12656 = true := by decide
theorem c276 : checkRun 12656 (chartKeys [7, 8] 0) 12688 = true := by decide
theorem c277 : checkRun 12688 (chartKeys [7, 8] 2) 12720 = true := by decide
theorem c278 : checkRun 12720 (chartKeys [7, 8] 4) 12752 = true := by decide
theorem c279 : checkRun 12752 (chartKeys [7, 8] 6) 12784 = true := by decide
theorem c280 : checkRun 12784 (chartKeys [2, 8] 0) 12816 = true := by decide
theorem c281 : checkRun 12816 (chartKeys [2, 8] 1) 12848 = true := by decide
theorem c282 : checkRun 12848 (chartKeys [2, 8] 4) 12880 = true := by decide
theorem c283 : checkRun 12880 (chartKeys [2, 8] 5) 12912 = true := by decide
theorem c284 : checkRun 12912 (chartKeys [6, 8] 0) 12944 = true := by decide
theorem c285 : checkRun 12944 (chartKeys [6, 8] 1) 12976 = true := by decide
theorem c286 : checkRun 12976 (chartKeys [6, 8] 4) 13008 = true := by decide
theorem c287 : checkRun 13008 (chartKeys [6, 8] 5) 13040 = true := by decide
theorem c288 : checkRun 13040 (chartKeys [1, 2, 8] 0) 13552 = true := by decide
theorem c289 : checkRun 13552 (chartKeys [1, 2, 8] 4) 14064 = true := by decide
theorem c290 : checkRun 14064 (chartKeys [1, 6, 8] 0) 14576 = true := by decide
theorem c291 : checkRun 14576 (chartKeys [1, 6, 8] 4) 15088 = true := by decide
theorem c292 : checkRun 15088 (chartKeys [5, 2, 8] 0) 15600 = true := by decide
theorem c293 : checkRun 15600 (chartKeys [5, 2, 8] 4) 16112 = true := by decide
theorem c294 : checkRun 16112 (chartKeys [5, 6, 8] 0) 16624 = true := by decide
theorem c295 : checkRun 16624 (chartKeys [5, 6, 8] 4) 17136 = true := by decide
theorem c296 : checkRun 17136 (chartKeys [4, 8] 0) 17168 = true := by decide
theorem c297 : checkRun 17168 (chartKeys [4, 8] 1) 17200 = true := by decide
theorem c298 : checkRun 17200 (chartKeys [4, 8] 2) 17232 = true := by decide
theorem c299 : checkRun 17232 (chartKeys [4, 8] 3) 17264 = true := by decide
theorem c300 : checkRun 17264 (chartKeys [1, 4, 8] 0) 17776 = true := by decide
theorem c301 : checkRun 17776 (chartKeys [1, 4, 8] 2) 18288 = true := by decide
theorem c302 : checkRun 18288 (chartKeys [3, 4, 8] 0) 18800 = true := by decide
theorem c303 : checkRun 18800 (chartKeys [3, 4, 8] 2) 19312 = true := by decide
theorem c304 : checkRun 19312 (chartKeys [2, 4, 8] 0) 19824 = true := by decide
theorem c305 : checkRun 19824 (chartKeys [2, 4, 8] 1) 20336 = true := by decide

end Wirkung.StabilizerRankT5.Rays
