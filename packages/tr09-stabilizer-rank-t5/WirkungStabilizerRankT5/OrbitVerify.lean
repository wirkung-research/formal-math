-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungStabilizerRankT5.OrbitData
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Wirkung.StabilizerRankT5.Peel

def checkQ14Stream (i r : Nat) : Bool := Nat.beq (orbQ14 i) (toQ14Fast r)

private theorem q14_c0 : checkBlocks checkQ14Stream orbRayBlk 5 0 256 = true := rfl
private theorem q14_c1 : checkBlocks checkQ14Stream orbRayBlk 5 256 256 = true := rfl
private theorem q14_c2 : checkBlocks checkQ14Stream orbRayBlk 5 512 256 = true := rfl
private theorem q14_c3 : checkBlocks checkQ14Stream orbRayBlk 5 768 256 = true := rfl
private theorem q14_c4 : checkBlocks checkQ14Stream orbRayBlk 5 1024 256 = true := rfl
private theorem q14_c5 : checkBlocks checkQ14Stream orbRayBlk 5 1280 256 = true := rfl
private theorem q14_c6 : checkBlocks checkQ14Stream orbRayBlk 5 1536 256 = true := rfl
private theorem q14_c7 : checkBlocks checkQ14Stream orbRayBlk 5 1792 256 = true := rfl
private theorem q14_c8 : checkBlocks checkQ14Stream orbRayBlk 5 2048 256 = true := rfl
private theorem q14_c9 : checkBlocks checkQ14Stream orbRayBlk 5 2304 256 = true := rfl
private theorem q14_c10 : checkBlocks checkQ14Stream orbRayBlk 5 2560 256 = true := rfl
private theorem q14_c11 : checkBlocks checkQ14Stream orbRayBlk 5 2816 256 = true := rfl
private theorem q14_c12 : checkBlocks checkQ14Stream orbRayBlk 5 3072 256 = true := rfl
private theorem q14_c13 : checkBlocks checkQ14Stream orbRayBlk 5 3328 256 = true := rfl
private theorem q14_c14 : checkBlocks checkQ14Stream orbRayBlk 5 3584 256 = true := rfl
private theorem q14_c15 : checkBlocks checkQ14Stream orbRayBlk 5 3840 256 = true := rfl
private theorem q14_c16 : checkBlocks checkQ14Stream orbRayBlk 5 4096 256 = true := rfl
private theorem q14_c17 : checkBlocks checkQ14Stream orbRayBlk 5 4352 256 = true := rfl
private theorem q14_c18 : checkBlocks checkQ14Stream orbRayBlk 5 4608 256 = true := rfl
private theorem q14_c19 : checkBlocks checkQ14Stream orbRayBlk 5 4864 256 = true := rfl
private theorem q14_c20 : checkBlocks checkQ14Stream orbRayBlk 5 5120 256 = true := rfl
private theorem q14_c21 : checkBlocks checkQ14Stream orbRayBlk 5 5376 256 = true := rfl
private theorem q14_c22 : checkBlocks checkQ14Stream orbRayBlk 5 5632 256 = true := rfl
private theorem q14_c23 : checkBlocks checkQ14Stream orbRayBlk 5 5888 256 = true := rfl
private theorem q14_c24 : checkBlocks checkQ14Stream orbRayBlk 5 6144 256 = true := rfl
private theorem q14_c25 : checkBlocks checkQ14Stream orbRayBlk 5 6400 256 = true := rfl
private theorem q14_c26 : checkBlocks checkQ14Stream orbRayBlk 5 6656 256 = true := rfl
private theorem q14_c27 : checkBlocks checkQ14Stream orbRayBlk 5 6912 256 = true := rfl
private theorem q14_c28 : checkBlocks checkQ14Stream orbRayBlk 5 7168 256 = true := rfl
private theorem q14_c29 : checkBlocks checkQ14Stream orbRayBlk 5 7424 256 = true := rfl
private theorem q14_c30 : checkBlocks checkQ14Stream orbRayBlk 5 7680 256 = true := rfl
private theorem q14_c31 : checkBlocks checkQ14Stream orbRayBlk 5 7936 256 = true := rfl
private theorem q14_c32 : checkBlocks checkQ14Stream orbRayBlk 5 8192 256 = true := rfl
private theorem q14_c33 : checkBlocks checkQ14Stream orbRayBlk 5 8448 256 = true := rfl
private theorem q14_c34 : checkBlocks checkQ14Stream orbRayBlk 5 8704 256 = true := rfl
private theorem q14_c35 : checkBlocks checkQ14Stream orbRayBlk 5 8960 256 = true := rfl
private theorem q14_c36 : checkBlocks checkQ14Stream orbRayBlk 5 9216 256 = true := rfl
private theorem q14_c37 : checkBlocks checkQ14Stream orbRayBlk 5 9472 256 = true := rfl
private theorem q14_c38 : checkBlocks checkQ14Stream orbRayBlk 5 9728 256 = true := rfl
private theorem q14_c39 : checkBlocks checkQ14Stream orbRayBlk 5 9984 256 = true := rfl
private theorem q14_c40 : checkBlocks checkQ14Stream orbRayBlk 5 10240 256 = true := rfl
private theorem q14_c41 : checkBlocks checkQ14Stream orbRayBlk 5 10496 256 = true := rfl
private theorem q14_c42 : checkBlocks checkQ14Stream orbRayBlk 5 10752 256 = true := rfl
private theorem q14_c43 : checkBlocks checkQ14Stream orbRayBlk 5 11008 256 = true := rfl
private theorem q14_c44 : checkBlocks checkQ14Stream orbRayBlk 5 11264 256 = true := rfl
private theorem q14_c45 : checkBlocks checkQ14Stream orbRayBlk 5 11520 256 = true := rfl
private theorem q14_c46 : checkBlocks checkQ14Stream orbRayBlk 5 11776 256 = true := rfl
private theorem q14_c47 : checkBlocks checkQ14Stream orbRayBlk 5 12032 256 = true := rfl
private theorem q14_c48 : checkBlocks checkQ14Stream orbRayBlk 5 12288 256 = true := rfl
private theorem q14_c49 : checkBlocks checkQ14Stream orbRayBlk 5 12544 256 = true := rfl
private theorem q14_c50 : checkBlocks checkQ14Stream orbRayBlk 5 12800 256 = true := rfl
private theorem q14_c51 : checkBlocks checkQ14Stream orbRayBlk 5 13056 256 = true := rfl
private theorem q14_c52 : checkBlocks checkQ14Stream orbRayBlk 5 13312 256 = true := rfl
private theorem q14_c53 : checkBlocks checkQ14Stream orbRayBlk 5 13568 256 = true := rfl
private theorem q14_c54 : checkBlocks checkQ14Stream orbRayBlk 5 13824 256 = true := rfl
private theorem q14_c55 : checkBlocks checkQ14Stream orbRayBlk 5 14080 256 = true := rfl
private theorem q14_c56 : checkBlocks checkQ14Stream orbRayBlk 5 14336 256 = true := rfl
private theorem q14_c57 : checkBlocks checkQ14Stream orbRayBlk 5 14592 256 = true := rfl
private theorem q14_c58 : checkBlocks checkQ14Stream orbRayBlk 5 14848 256 = true := rfl
private theorem q14_c59 : checkBlocks checkQ14Stream orbRayBlk 5 15104 256 = true := rfl
private theorem q14_c60 : checkBlocks checkQ14Stream orbRayBlk 5 15360 256 = true := rfl
private theorem q14_c61 : checkBlocks checkQ14Stream orbRayBlk 5 15616 256 = true := rfl
private theorem q14_c62 : checkBlocks checkQ14Stream orbRayBlk 5 15872 256 = true := rfl
private theorem q14_c63 : checkBlocks checkQ14Stream orbRayBlk 5 16128 256 = true := rfl
private theorem q14_c64 : checkBlocks checkQ14Stream orbRayBlk 5 16384 256 = true := rfl
private theorem q14_c65 : checkBlocks checkQ14Stream orbRayBlk 5 16640 256 = true := rfl
private theorem q14_c66 : checkBlocks checkQ14Stream orbRayBlk 5 16896 256 = true := rfl
private theorem q14_c67 : checkBlocks checkQ14Stream orbRayBlk 5 17152 256 = true := rfl
private theorem q14_c68 : checkBlocks checkQ14Stream orbRayBlk 5 17408 256 = true := rfl
private theorem q14_c69 : checkBlocks checkQ14Stream orbRayBlk 5 17664 256 = true := rfl
private theorem q14_c70 : checkBlocks checkQ14Stream orbRayBlk 5 17920 256 = true := rfl
private theorem q14_c71 : checkBlocks checkQ14Stream orbRayBlk 5 18176 256 = true := rfl
private theorem q14_c72 : checkBlocks checkQ14Stream orbRayBlk 5 18432 256 = true := rfl
private theorem q14_c73 : checkBlocks checkQ14Stream orbRayBlk 5 18688 256 = true := rfl
private theorem q14_c74 : checkBlocks checkQ14Stream orbRayBlk 5 18944 256 = true := rfl
private theorem q14_c75 : checkBlocks checkQ14Stream orbRayBlk 5 19200 256 = true := rfl
private theorem q14_c76 : checkBlocks checkQ14Stream orbRayBlk 5 19456 256 = true := rfl
private theorem q14_c77 : checkBlocks checkQ14Stream orbRayBlk 5 19712 256 = true := rfl
private theorem q14_c78 : checkBlocks checkQ14Stream orbRayBlk 5 19968 256 = true := rfl
private theorem q14_c79 : checkBlocks checkQ14Stream orbRayBlk 5 20224 256 = true := rfl
private theorem q14_c80 : checkBlocks checkQ14Stream orbRayBlk 5 20480 256 = true := rfl
private theorem q14_c81 : checkBlocks checkQ14Stream orbRayBlk 5 20736 256 = true := rfl
private theorem q14_c82 : checkBlocks checkQ14Stream orbRayBlk 5 20992 256 = true := rfl
private theorem q14_c83 : checkBlocks checkQ14Stream orbRayBlk 5 21248 256 = true := rfl
private theorem q14_c84 : checkBlocks checkQ14Stream orbRayBlk 5 21504 256 = true := rfl
private theorem q14_c85 : checkBlocks checkQ14Stream orbRayBlk 5 21760 256 = true := rfl
private theorem q14_c86 : checkBlocks checkQ14Stream orbRayBlk 5 22016 256 = true := rfl
private theorem q14_c87 : checkBlocks checkQ14Stream orbRayBlk 5 22272 256 = true := rfl
private theorem q14_c88 : checkBlocks checkQ14Stream orbRayBlk 5 22528 256 = true := rfl
private theorem q14_c89 : checkBlocks checkQ14Stream orbRayBlk 5 22784 256 = true := rfl
private theorem q14_c90 : checkBlocks checkQ14Stream orbRayBlk 5 23040 256 = true := rfl
private theorem q14_c91 : checkBlocks checkQ14Stream orbRayBlk 5 23296 256 = true := rfl
private theorem q14_c92 : checkBlocks checkQ14Stream orbRayBlk 5 23552 256 = true := rfl
private theorem q14_c93 : checkBlocks checkQ14Stream orbRayBlk 5 23808 256 = true := rfl
private theorem q14_c94 : checkBlocks checkQ14Stream orbRayBlk 5 24064 256 = true := rfl
private theorem q14_c95 : checkBlocks checkQ14Stream orbRayBlk 5 24320 256 = true := rfl
private theorem q14_c96 : checkBlocks checkQ14Stream orbRayBlk 5 24576 256 = true := rfl
private theorem q14_c97 : checkBlocks checkQ14Stream orbRayBlk 5 24832 256 = true := rfl
private theorem q14_c98 : checkBlocks checkQ14Stream orbRayBlk 5 25088 256 = true := rfl
private theorem q14_c99 : checkBlocks checkQ14Stream orbRayBlk 5 25344 256 = true := rfl
private theorem q14_c100 : checkBlocks checkQ14Stream orbRayBlk 5 25600 256 = true := rfl
private theorem q14_c101 : checkBlocks checkQ14Stream orbRayBlk 5 25856 256 = true := rfl
private theorem q14_c102 : checkBlocks checkQ14Stream orbRayBlk 5 26112 256 = true := rfl
private theorem q14_c103 : checkBlocks checkQ14Stream orbRayBlk 5 26368 256 = true := rfl
private theorem q14_c104 : checkBlocks checkQ14Stream orbRayBlk 5 26624 256 = true := rfl
private theorem q14_c105 : checkBlocks checkQ14Stream orbRayBlk 5 26880 256 = true := rfl
private theorem q14_c106 : checkBlocks checkQ14Stream orbRayBlk 5 27136 256 = true := rfl
private theorem q14_c107 : checkBlocks checkQ14Stream orbRayBlk 5 27392 256 = true := rfl
private theorem q14_c108 : checkBlocks checkQ14Stream orbRayBlk 5 27648 256 = true := rfl
private theorem q14_c109 : checkBlocks checkQ14Stream orbRayBlk 5 27904 256 = true := rfl
private theorem q14_c110 : checkBlocks checkQ14Stream orbRayBlk 5 28160 256 = true := rfl
private theorem q14_c111 : checkBlocks checkQ14Stream orbRayBlk 5 28416 256 = true := rfl
private theorem q14_c112 : checkBlocks checkQ14Stream orbRayBlk 5 28672 256 = true := rfl
private theorem q14_c113 : checkBlocks checkQ14Stream orbRayBlk 5 28928 256 = true := rfl
private theorem q14_c114 : checkBlocks checkQ14Stream orbRayBlk 5 29184 256 = true := rfl
private theorem q14_c115 : checkBlocks checkQ14Stream orbRayBlk 5 29440 256 = true := rfl
private theorem q14_c116 : checkBlocks checkQ14Stream orbRayBlk 5 29696 256 = true := rfl
private theorem q14_c117 : checkBlocks checkQ14Stream orbRayBlk 5 29952 256 = true := rfl
private theorem q14_c118 : checkBlocks checkQ14Stream orbRayBlk 5 30208 256 = true := rfl
private theorem q14_c119 : checkBlocks checkQ14Stream orbRayBlk 5 30464 256 = true := rfl
private theorem q14_c120 : checkBlocks checkQ14Stream orbRayBlk 5 30720 256 = true := rfl
private theorem q14_c121 : checkBlocks checkQ14Stream orbRayBlk 5 30976 256 = true := rfl
private theorem q14_c122 : checkBlocks checkQ14Stream orbRayBlk 5 31232 256 = true := rfl
private theorem q14_c123 : checkBlocks checkQ14Stream orbRayBlk 5 31488 256 = true := rfl
private theorem q14_c124 : checkBlocks checkQ14Stream orbRayBlk 5 31744 256 = true := rfl
private theorem q14_c125 : checkBlocks checkQ14Stream orbRayBlk 5 32000 256 = true := rfl
private theorem q14_c126 : checkBlocks checkQ14Stream orbRayBlk 5 32256 256 = true := rfl
private theorem q14_c127 : checkBlocks checkQ14Stream orbRayBlk 5 32512 256 = true := rfl
private theorem q14_c128 : checkBlocks checkQ14Stream orbRayBlk 5 32768 256 = true := rfl
private theorem q14_c129 : checkBlocks checkQ14Stream orbRayBlk 5 33024 256 = true := rfl
private theorem q14_c130 : checkBlocks checkQ14Stream orbRayBlk 5 33280 256 = true := rfl
private theorem q14_c131 : checkBlocks checkQ14Stream orbRayBlk 5 33536 256 = true := rfl
private theorem q14_c132 : checkBlocks checkQ14Stream orbRayBlk 5 33792 256 = true := rfl
private theorem q14_c133 : checkBlocks checkQ14Stream orbRayBlk 5 34048 256 = true := rfl
private theorem q14_c134 : checkBlocks checkQ14Stream orbRayBlk 5 34304 256 = true := rfl
private theorem q14_c135 : checkBlocks checkQ14Stream orbRayBlk 5 34560 256 = true := rfl
private theorem q14_c136 : checkBlocks checkQ14Stream orbRayBlk 5 34816 256 = true := rfl
private theorem q14_c137 : checkBlocks checkQ14Stream orbRayBlk 5 35072 256 = true := rfl
private theorem q14_c138 : checkBlocks checkQ14Stream orbRayBlk 5 35328 256 = true := rfl
private theorem q14_c139 : checkBlocks checkQ14Stream orbRayBlk 5 35584 256 = true := rfl
private theorem q14_c140 : checkBlocks checkQ14Stream orbRayBlk 5 35840 256 = true := rfl
private theorem q14_c141 : checkBlocks checkQ14Stream orbRayBlk 5 36096 256 = true := rfl
private theorem q14_c142 : checkBlocks checkQ14Stream orbRayBlk 5 36352 256 = true := rfl
private theorem q14_c143 : checkBlocks checkQ14Stream orbRayBlk 5 36608 112 = true := rfl
theorem orbQ14_all_ok : AllOk (fun i => checkQ14Stream i (orbRay i) = true) 0 36720 := by
  have h := checkBlocks_allOk 5 0 256 q14_c0
  have h := AllOk_join h (checkBlocks_allOk 5 256 256 q14_c1)
  have h := AllOk_join h (checkBlocks_allOk 5 512 256 q14_c2)
  have h := AllOk_join h (checkBlocks_allOk 5 768 256 q14_c3)
  have h := AllOk_join h (checkBlocks_allOk 5 1024 256 q14_c4)
  have h := AllOk_join h (checkBlocks_allOk 5 1280 256 q14_c5)
  have h := AllOk_join h (checkBlocks_allOk 5 1536 256 q14_c6)
  have h := AllOk_join h (checkBlocks_allOk 5 1792 256 q14_c7)
  have h := AllOk_join h (checkBlocks_allOk 5 2048 256 q14_c8)
  have h := AllOk_join h (checkBlocks_allOk 5 2304 256 q14_c9)
  have h := AllOk_join h (checkBlocks_allOk 5 2560 256 q14_c10)
  have h := AllOk_join h (checkBlocks_allOk 5 2816 256 q14_c11)
  have h := AllOk_join h (checkBlocks_allOk 5 3072 256 q14_c12)
  have h := AllOk_join h (checkBlocks_allOk 5 3328 256 q14_c13)
  have h := AllOk_join h (checkBlocks_allOk 5 3584 256 q14_c14)
  have h := AllOk_join h (checkBlocks_allOk 5 3840 256 q14_c15)
  have h := AllOk_join h (checkBlocks_allOk 5 4096 256 q14_c16)
  have h := AllOk_join h (checkBlocks_allOk 5 4352 256 q14_c17)
  have h := AllOk_join h (checkBlocks_allOk 5 4608 256 q14_c18)
  have h := AllOk_join h (checkBlocks_allOk 5 4864 256 q14_c19)
  have h := AllOk_join h (checkBlocks_allOk 5 5120 256 q14_c20)
  have h := AllOk_join h (checkBlocks_allOk 5 5376 256 q14_c21)
  have h := AllOk_join h (checkBlocks_allOk 5 5632 256 q14_c22)
  have h := AllOk_join h (checkBlocks_allOk 5 5888 256 q14_c23)
  have h := AllOk_join h (checkBlocks_allOk 5 6144 256 q14_c24)
  have h := AllOk_join h (checkBlocks_allOk 5 6400 256 q14_c25)
  have h := AllOk_join h (checkBlocks_allOk 5 6656 256 q14_c26)
  have h := AllOk_join h (checkBlocks_allOk 5 6912 256 q14_c27)
  have h := AllOk_join h (checkBlocks_allOk 5 7168 256 q14_c28)
  have h := AllOk_join h (checkBlocks_allOk 5 7424 256 q14_c29)
  have h := AllOk_join h (checkBlocks_allOk 5 7680 256 q14_c30)
  have h := AllOk_join h (checkBlocks_allOk 5 7936 256 q14_c31)
  have h := AllOk_join h (checkBlocks_allOk 5 8192 256 q14_c32)
  have h := AllOk_join h (checkBlocks_allOk 5 8448 256 q14_c33)
  have h := AllOk_join h (checkBlocks_allOk 5 8704 256 q14_c34)
  have h := AllOk_join h (checkBlocks_allOk 5 8960 256 q14_c35)
  have h := AllOk_join h (checkBlocks_allOk 5 9216 256 q14_c36)
  have h := AllOk_join h (checkBlocks_allOk 5 9472 256 q14_c37)
  have h := AllOk_join h (checkBlocks_allOk 5 9728 256 q14_c38)
  have h := AllOk_join h (checkBlocks_allOk 5 9984 256 q14_c39)
  have h := AllOk_join h (checkBlocks_allOk 5 10240 256 q14_c40)
  have h := AllOk_join h (checkBlocks_allOk 5 10496 256 q14_c41)
  have h := AllOk_join h (checkBlocks_allOk 5 10752 256 q14_c42)
  have h := AllOk_join h (checkBlocks_allOk 5 11008 256 q14_c43)
  have h := AllOk_join h (checkBlocks_allOk 5 11264 256 q14_c44)
  have h := AllOk_join h (checkBlocks_allOk 5 11520 256 q14_c45)
  have h := AllOk_join h (checkBlocks_allOk 5 11776 256 q14_c46)
  have h := AllOk_join h (checkBlocks_allOk 5 12032 256 q14_c47)
  have h := AllOk_join h (checkBlocks_allOk 5 12288 256 q14_c48)
  have h := AllOk_join h (checkBlocks_allOk 5 12544 256 q14_c49)
  have h := AllOk_join h (checkBlocks_allOk 5 12800 256 q14_c50)
  have h := AllOk_join h (checkBlocks_allOk 5 13056 256 q14_c51)
  have h := AllOk_join h (checkBlocks_allOk 5 13312 256 q14_c52)
  have h := AllOk_join h (checkBlocks_allOk 5 13568 256 q14_c53)
  have h := AllOk_join h (checkBlocks_allOk 5 13824 256 q14_c54)
  have h := AllOk_join h (checkBlocks_allOk 5 14080 256 q14_c55)
  have h := AllOk_join h (checkBlocks_allOk 5 14336 256 q14_c56)
  have h := AllOk_join h (checkBlocks_allOk 5 14592 256 q14_c57)
  have h := AllOk_join h (checkBlocks_allOk 5 14848 256 q14_c58)
  have h := AllOk_join h (checkBlocks_allOk 5 15104 256 q14_c59)
  have h := AllOk_join h (checkBlocks_allOk 5 15360 256 q14_c60)
  have h := AllOk_join h (checkBlocks_allOk 5 15616 256 q14_c61)
  have h := AllOk_join h (checkBlocks_allOk 5 15872 256 q14_c62)
  have h := AllOk_join h (checkBlocks_allOk 5 16128 256 q14_c63)
  have h := AllOk_join h (checkBlocks_allOk 5 16384 256 q14_c64)
  have h := AllOk_join h (checkBlocks_allOk 5 16640 256 q14_c65)
  have h := AllOk_join h (checkBlocks_allOk 5 16896 256 q14_c66)
  have h := AllOk_join h (checkBlocks_allOk 5 17152 256 q14_c67)
  have h := AllOk_join h (checkBlocks_allOk 5 17408 256 q14_c68)
  have h := AllOk_join h (checkBlocks_allOk 5 17664 256 q14_c69)
  have h := AllOk_join h (checkBlocks_allOk 5 17920 256 q14_c70)
  have h := AllOk_join h (checkBlocks_allOk 5 18176 256 q14_c71)
  have h := AllOk_join h (checkBlocks_allOk 5 18432 256 q14_c72)
  have h := AllOk_join h (checkBlocks_allOk 5 18688 256 q14_c73)
  have h := AllOk_join h (checkBlocks_allOk 5 18944 256 q14_c74)
  have h := AllOk_join h (checkBlocks_allOk 5 19200 256 q14_c75)
  have h := AllOk_join h (checkBlocks_allOk 5 19456 256 q14_c76)
  have h := AllOk_join h (checkBlocks_allOk 5 19712 256 q14_c77)
  have h := AllOk_join h (checkBlocks_allOk 5 19968 256 q14_c78)
  have h := AllOk_join h (checkBlocks_allOk 5 20224 256 q14_c79)
  have h := AllOk_join h (checkBlocks_allOk 5 20480 256 q14_c80)
  have h := AllOk_join h (checkBlocks_allOk 5 20736 256 q14_c81)
  have h := AllOk_join h (checkBlocks_allOk 5 20992 256 q14_c82)
  have h := AllOk_join h (checkBlocks_allOk 5 21248 256 q14_c83)
  have h := AllOk_join h (checkBlocks_allOk 5 21504 256 q14_c84)
  have h := AllOk_join h (checkBlocks_allOk 5 21760 256 q14_c85)
  have h := AllOk_join h (checkBlocks_allOk 5 22016 256 q14_c86)
  have h := AllOk_join h (checkBlocks_allOk 5 22272 256 q14_c87)
  have h := AllOk_join h (checkBlocks_allOk 5 22528 256 q14_c88)
  have h := AllOk_join h (checkBlocks_allOk 5 22784 256 q14_c89)
  have h := AllOk_join h (checkBlocks_allOk 5 23040 256 q14_c90)
  have h := AllOk_join h (checkBlocks_allOk 5 23296 256 q14_c91)
  have h := AllOk_join h (checkBlocks_allOk 5 23552 256 q14_c92)
  have h := AllOk_join h (checkBlocks_allOk 5 23808 256 q14_c93)
  have h := AllOk_join h (checkBlocks_allOk 5 24064 256 q14_c94)
  have h := AllOk_join h (checkBlocks_allOk 5 24320 256 q14_c95)
  have h := AllOk_join h (checkBlocks_allOk 5 24576 256 q14_c96)
  have h := AllOk_join h (checkBlocks_allOk 5 24832 256 q14_c97)
  have h := AllOk_join h (checkBlocks_allOk 5 25088 256 q14_c98)
  have h := AllOk_join h (checkBlocks_allOk 5 25344 256 q14_c99)
  have h := AllOk_join h (checkBlocks_allOk 5 25600 256 q14_c100)
  have h := AllOk_join h (checkBlocks_allOk 5 25856 256 q14_c101)
  have h := AllOk_join h (checkBlocks_allOk 5 26112 256 q14_c102)
  have h := AllOk_join h (checkBlocks_allOk 5 26368 256 q14_c103)
  have h := AllOk_join h (checkBlocks_allOk 5 26624 256 q14_c104)
  have h := AllOk_join h (checkBlocks_allOk 5 26880 256 q14_c105)
  have h := AllOk_join h (checkBlocks_allOk 5 27136 256 q14_c106)
  have h := AllOk_join h (checkBlocks_allOk 5 27392 256 q14_c107)
  have h := AllOk_join h (checkBlocks_allOk 5 27648 256 q14_c108)
  have h := AllOk_join h (checkBlocks_allOk 5 27904 256 q14_c109)
  have h := AllOk_join h (checkBlocks_allOk 5 28160 256 q14_c110)
  have h := AllOk_join h (checkBlocks_allOk 5 28416 256 q14_c111)
  have h := AllOk_join h (checkBlocks_allOk 5 28672 256 q14_c112)
  have h := AllOk_join h (checkBlocks_allOk 5 28928 256 q14_c113)
  have h := AllOk_join h (checkBlocks_allOk 5 29184 256 q14_c114)
  have h := AllOk_join h (checkBlocks_allOk 5 29440 256 q14_c115)
  have h := AllOk_join h (checkBlocks_allOk 5 29696 256 q14_c116)
  have h := AllOk_join h (checkBlocks_allOk 5 29952 256 q14_c117)
  have h := AllOk_join h (checkBlocks_allOk 5 30208 256 q14_c118)
  have h := AllOk_join h (checkBlocks_allOk 5 30464 256 q14_c119)
  have h := AllOk_join h (checkBlocks_allOk 5 30720 256 q14_c120)
  have h := AllOk_join h (checkBlocks_allOk 5 30976 256 q14_c121)
  have h := AllOk_join h (checkBlocks_allOk 5 31232 256 q14_c122)
  have h := AllOk_join h (checkBlocks_allOk 5 31488 256 q14_c123)
  have h := AllOk_join h (checkBlocks_allOk 5 31744 256 q14_c124)
  have h := AllOk_join h (checkBlocks_allOk 5 32000 256 q14_c125)
  have h := AllOk_join h (checkBlocks_allOk 5 32256 256 q14_c126)
  have h := AllOk_join h (checkBlocks_allOk 5 32512 256 q14_c127)
  have h := AllOk_join h (checkBlocks_allOk 5 32768 256 q14_c128)
  have h := AllOk_join h (checkBlocks_allOk 5 33024 256 q14_c129)
  have h := AllOk_join h (checkBlocks_allOk 5 33280 256 q14_c130)
  have h := AllOk_join h (checkBlocks_allOk 5 33536 256 q14_c131)
  have h := AllOk_join h (checkBlocks_allOk 5 33792 256 q14_c132)
  have h := AllOk_join h (checkBlocks_allOk 5 34048 256 q14_c133)
  have h := AllOk_join h (checkBlocks_allOk 5 34304 256 q14_c134)
  have h := AllOk_join h (checkBlocks_allOk 5 34560 256 q14_c135)
  have h := AllOk_join h (checkBlocks_allOk 5 34816 256 q14_c136)
  have h := AllOk_join h (checkBlocks_allOk 5 35072 256 q14_c137)
  have h := AllOk_join h (checkBlocks_allOk 5 35328 256 q14_c138)
  have h := AllOk_join h (checkBlocks_allOk 5 35584 256 q14_c139)
  have h := AllOk_join h (checkBlocks_allOk 5 35840 256 q14_c140)
  have h := AllOk_join h (checkBlocks_allOk 5 36096 256 q14_c141)
  have h := AllOk_join h (checkBlocks_allOk 5 36352 256 q14_c142)
  have h := AllOk_join h (checkBlocks_allOk 5 36608 112 q14_c143)
  exact h

def checkParStream (s i r : Nat) : Bool :=
  let w := orbParent i
  let ph := Nat.land w 3
  let g := Nat.land (Nat.shiftRight w 2) 7
  let p := Nat.shiftRight w 5
  Nat.ble g 5 && Nat.ble (orbStart s) p && Nat.ble (Nat.add p 1) i && Nat.beq (scaleRawFast ph (applyGenFast g (orbRay p))) r

private theorem par_0_0 : checkBlocks (checkParStream 0) orbRayBlk 5 1 256 = true := rfl
private theorem par_0_1 : checkBlocks (checkParStream 0) orbRayBlk 5 257 256 = true := rfl
private theorem par_0_2 : checkBlocks (checkParStream 0) orbRayBlk 5 513 256 = true := rfl
private theorem par_0_3 : checkBlocks (checkParStream 0) orbRayBlk 5 769 256 = true := rfl
private theorem par_0_4 : checkBlocks (checkParStream 0) orbRayBlk 5 1025 256 = true := rfl
private theorem par_0_5 : checkBlocks (checkParStream 0) orbRayBlk 5 1281 255 = true := rfl
theorem orbPar_ok_0 : AllOk (fun i => checkParStream 0 i (orbRay i) = true) 1 1536 := by
  have h := checkBlocks_allOk 5 1 256 par_0_0
  have h := AllOk_join h (checkBlocks_allOk 5 257 256 par_0_1)
  have h := AllOk_join h (checkBlocks_allOk 5 513 256 par_0_2)
  have h := AllOk_join h (checkBlocks_allOk 5 769 256 par_0_3)
  have h := AllOk_join h (checkBlocks_allOk 5 1025 256 par_0_4)
  have h := AllOk_join h (checkBlocks_allOk 5 1281 255 par_0_5)
  exact h
private theorem par_1_0 : checkBlocks (checkParStream 1) orbRayBlk 5 1537 256 = true := rfl
private theorem par_1_1 : checkBlocks (checkParStream 1) orbRayBlk 5 1793 256 = true := rfl
private theorem par_1_2 : checkBlocks (checkParStream 1) orbRayBlk 5 2049 256 = true := rfl
private theorem par_1_3 : checkBlocks (checkParStream 1) orbRayBlk 5 2305 256 = true := rfl
private theorem par_1_4 : checkBlocks (checkParStream 1) orbRayBlk 5 2561 256 = true := rfl
private theorem par_1_5 : checkBlocks (checkParStream 1) orbRayBlk 5 2817 255 = true := rfl
theorem orbPar_ok_1 : AllOk (fun i => checkParStream 1 i (orbRay i) = true) 1537 3072 := by
  have h := checkBlocks_allOk 5 1537 256 par_1_0
  have h := AllOk_join h (checkBlocks_allOk 5 1793 256 par_1_1)
  have h := AllOk_join h (checkBlocks_allOk 5 2049 256 par_1_2)
  have h := AllOk_join h (checkBlocks_allOk 5 2305 256 par_1_3)
  have h := AllOk_join h (checkBlocks_allOk 5 2561 256 par_1_4)
  have h := AllOk_join h (checkBlocks_allOk 5 2817 255 par_1_5)
  exact h
private theorem par_2_0 : checkBlocks (checkParStream 2) orbRayBlk 5 3073 256 = true := rfl
private theorem par_2_1 : checkBlocks (checkParStream 2) orbRayBlk 5 3329 256 = true := rfl
private theorem par_2_2 : checkBlocks (checkParStream 2) orbRayBlk 5 3585 256 = true := rfl
private theorem par_2_3 : checkBlocks (checkParStream 2) orbRayBlk 5 3841 256 = true := rfl
private theorem par_2_4 : checkBlocks (checkParStream 2) orbRayBlk 5 4097 256 = true := rfl
private theorem par_2_5 : checkBlocks (checkParStream 2) orbRayBlk 5 4353 255 = true := rfl
theorem orbPar_ok_2 : AllOk (fun i => checkParStream 2 i (orbRay i) = true) 3073 4608 := by
  have h := checkBlocks_allOk 5 3073 256 par_2_0
  have h := AllOk_join h (checkBlocks_allOk 5 3329 256 par_2_1)
  have h := AllOk_join h (checkBlocks_allOk 5 3585 256 par_2_2)
  have h := AllOk_join h (checkBlocks_allOk 5 3841 256 par_2_3)
  have h := AllOk_join h (checkBlocks_allOk 5 4097 256 par_2_4)
  have h := AllOk_join h (checkBlocks_allOk 5 4353 255 par_2_5)
  exact h
private theorem par_3_0 : checkBlocks (checkParStream 3) orbRayBlk 5 4609 256 = true := rfl
private theorem par_3_1 : checkBlocks (checkParStream 3) orbRayBlk 5 4865 256 = true := rfl
private theorem par_3_2 : checkBlocks (checkParStream 3) orbRayBlk 5 5121 256 = true := rfl
private theorem par_3_3 : checkBlocks (checkParStream 3) orbRayBlk 5 5377 256 = true := rfl
private theorem par_3_4 : checkBlocks (checkParStream 3) orbRayBlk 5 5633 256 = true := rfl
private theorem par_3_5 : checkBlocks (checkParStream 3) orbRayBlk 5 5889 255 = true := rfl
theorem orbPar_ok_3 : AllOk (fun i => checkParStream 3 i (orbRay i) = true) 4609 6144 := by
  have h := checkBlocks_allOk 5 4609 256 par_3_0
  have h := AllOk_join h (checkBlocks_allOk 5 4865 256 par_3_1)
  have h := AllOk_join h (checkBlocks_allOk 5 5121 256 par_3_2)
  have h := AllOk_join h (checkBlocks_allOk 5 5377 256 par_3_3)
  have h := AllOk_join h (checkBlocks_allOk 5 5633 256 par_3_4)
  have h := AllOk_join h (checkBlocks_allOk 5 5889 255 par_3_5)
  exact h
private theorem par_4_0 : checkBlocks (checkParStream 4) orbRayBlk 5 6145 256 = true := rfl
private theorem par_4_1 : checkBlocks (checkParStream 4) orbRayBlk 5 6401 256 = true := rfl
private theorem par_4_2 : checkBlocks (checkParStream 4) orbRayBlk 5 6657 256 = true := rfl
private theorem par_4_3 : checkBlocks (checkParStream 4) orbRayBlk 5 6913 256 = true := rfl
private theorem par_4_4 : checkBlocks (checkParStream 4) orbRayBlk 5 7169 256 = true := rfl
private theorem par_4_5 : checkBlocks (checkParStream 4) orbRayBlk 5 7425 255 = true := rfl
theorem orbPar_ok_4 : AllOk (fun i => checkParStream 4 i (orbRay i) = true) 6145 7680 := by
  have h := checkBlocks_allOk 5 6145 256 par_4_0
  have h := AllOk_join h (checkBlocks_allOk 5 6401 256 par_4_1)
  have h := AllOk_join h (checkBlocks_allOk 5 6657 256 par_4_2)
  have h := AllOk_join h (checkBlocks_allOk 5 6913 256 par_4_3)
  have h := AllOk_join h (checkBlocks_allOk 5 7169 256 par_4_4)
  have h := AllOk_join h (checkBlocks_allOk 5 7425 255 par_4_5)
  exact h
private theorem par_5_0 : checkBlocks (checkParStream 5) orbRayBlk 5 7681 256 = true := rfl
private theorem par_5_1 : checkBlocks (checkParStream 5) orbRayBlk 5 7937 256 = true := rfl
private theorem par_5_2 : checkBlocks (checkParStream 5) orbRayBlk 5 8193 256 = true := rfl
private theorem par_5_3 : checkBlocks (checkParStream 5) orbRayBlk 5 8449 256 = true := rfl
private theorem par_5_4 : checkBlocks (checkParStream 5) orbRayBlk 5 8705 256 = true := rfl
private theorem par_5_5 : checkBlocks (checkParStream 5) orbRayBlk 5 8961 255 = true := rfl
theorem orbPar_ok_5 : AllOk (fun i => checkParStream 5 i (orbRay i) = true) 7681 9216 := by
  have h := checkBlocks_allOk 5 7681 256 par_5_0
  have h := AllOk_join h (checkBlocks_allOk 5 7937 256 par_5_1)
  have h := AllOk_join h (checkBlocks_allOk 5 8193 256 par_5_2)
  have h := AllOk_join h (checkBlocks_allOk 5 8449 256 par_5_3)
  have h := AllOk_join h (checkBlocks_allOk 5 8705 256 par_5_4)
  have h := AllOk_join h (checkBlocks_allOk 5 8961 255 par_5_5)
  exact h
private theorem par_6_0 : checkBlocks (checkParStream 6) orbRayBlk 5 9217 256 = true := rfl
private theorem par_6_1 : checkBlocks (checkParStream 6) orbRayBlk 5 9473 256 = true := rfl
private theorem par_6_2 : checkBlocks (checkParStream 6) orbRayBlk 5 9729 256 = true := rfl
private theorem par_6_3 : checkBlocks (checkParStream 6) orbRayBlk 5 9985 256 = true := rfl
private theorem par_6_4 : checkBlocks (checkParStream 6) orbRayBlk 5 10241 256 = true := rfl
private theorem par_6_5 : checkBlocks (checkParStream 6) orbRayBlk 5 10497 255 = true := rfl
theorem orbPar_ok_6 : AllOk (fun i => checkParStream 6 i (orbRay i) = true) 9217 10752 := by
  have h := checkBlocks_allOk 5 9217 256 par_6_0
  have h := AllOk_join h (checkBlocks_allOk 5 9473 256 par_6_1)
  have h := AllOk_join h (checkBlocks_allOk 5 9729 256 par_6_2)
  have h := AllOk_join h (checkBlocks_allOk 5 9985 256 par_6_3)
  have h := AllOk_join h (checkBlocks_allOk 5 10241 256 par_6_4)
  have h := AllOk_join h (checkBlocks_allOk 5 10497 255 par_6_5)
  exact h
private theorem par_7_0 : checkBlocks (checkParStream 7) orbRayBlk 5 10753 256 = true := rfl
private theorem par_7_1 : checkBlocks (checkParStream 7) orbRayBlk 5 11009 256 = true := rfl
private theorem par_7_2 : checkBlocks (checkParStream 7) orbRayBlk 5 11265 256 = true := rfl
private theorem par_7_3 : checkBlocks (checkParStream 7) orbRayBlk 5 11521 256 = true := rfl
private theorem par_7_4 : checkBlocks (checkParStream 7) orbRayBlk 5 11777 256 = true := rfl
private theorem par_7_5 : checkBlocks (checkParStream 7) orbRayBlk 5 12033 255 = true := rfl
theorem orbPar_ok_7 : AllOk (fun i => checkParStream 7 i (orbRay i) = true) 10753 12288 := by
  have h := checkBlocks_allOk 5 10753 256 par_7_0
  have h := AllOk_join h (checkBlocks_allOk 5 11009 256 par_7_1)
  have h := AllOk_join h (checkBlocks_allOk 5 11265 256 par_7_2)
  have h := AllOk_join h (checkBlocks_allOk 5 11521 256 par_7_3)
  have h := AllOk_join h (checkBlocks_allOk 5 11777 256 par_7_4)
  have h := AllOk_join h (checkBlocks_allOk 5 12033 255 par_7_5)
  exact h
private theorem par_8_0 : checkBlocks (checkParStream 8) orbRayBlk 5 12289 256 = true := rfl
private theorem par_8_1 : checkBlocks (checkParStream 8) orbRayBlk 5 12545 256 = true := rfl
private theorem par_8_2 : checkBlocks (checkParStream 8) orbRayBlk 5 12801 256 = true := rfl
private theorem par_8_3 : checkBlocks (checkParStream 8) orbRayBlk 5 13057 256 = true := rfl
private theorem par_8_4 : checkBlocks (checkParStream 8) orbRayBlk 5 13313 256 = true := rfl
private theorem par_8_5 : checkBlocks (checkParStream 8) orbRayBlk 5 13569 255 = true := rfl
theorem orbPar_ok_8 : AllOk (fun i => checkParStream 8 i (orbRay i) = true) 12289 13824 := by
  have h := checkBlocks_allOk 5 12289 256 par_8_0
  have h := AllOk_join h (checkBlocks_allOk 5 12545 256 par_8_1)
  have h := AllOk_join h (checkBlocks_allOk 5 12801 256 par_8_2)
  have h := AllOk_join h (checkBlocks_allOk 5 13057 256 par_8_3)
  have h := AllOk_join h (checkBlocks_allOk 5 13313 256 par_8_4)
  have h := AllOk_join h (checkBlocks_allOk 5 13569 255 par_8_5)
  exact h
private theorem par_9_0 : checkBlocks (checkParStream 9) orbRayBlk 5 13825 256 = true := rfl
private theorem par_9_1 : checkBlocks (checkParStream 9) orbRayBlk 5 14081 256 = true := rfl
private theorem par_9_2 : checkBlocks (checkParStream 9) orbRayBlk 5 14337 256 = true := rfl
private theorem par_9_3 : checkBlocks (checkParStream 9) orbRayBlk 5 14593 256 = true := rfl
private theorem par_9_4 : checkBlocks (checkParStream 9) orbRayBlk 5 14849 256 = true := rfl
private theorem par_9_5 : checkBlocks (checkParStream 9) orbRayBlk 5 15105 255 = true := rfl
theorem orbPar_ok_9 : AllOk (fun i => checkParStream 9 i (orbRay i) = true) 13825 15360 := by
  have h := checkBlocks_allOk 5 13825 256 par_9_0
  have h := AllOk_join h (checkBlocks_allOk 5 14081 256 par_9_1)
  have h := AllOk_join h (checkBlocks_allOk 5 14337 256 par_9_2)
  have h := AllOk_join h (checkBlocks_allOk 5 14593 256 par_9_3)
  have h := AllOk_join h (checkBlocks_allOk 5 14849 256 par_9_4)
  have h := AllOk_join h (checkBlocks_allOk 5 15105 255 par_9_5)
  exact h
private theorem par_10_0 : checkBlocks (checkParStream 10) orbRayBlk 5 15361 256 = true := rfl
private theorem par_10_1 : checkBlocks (checkParStream 10) orbRayBlk 5 15617 256 = true := rfl
private theorem par_10_2 : checkBlocks (checkParStream 10) orbRayBlk 5 15873 255 = true := rfl
theorem orbPar_ok_10 : AllOk (fun i => checkParStream 10 i (orbRay i) = true) 15361 16128 := by
  have h := checkBlocks_allOk 5 15361 256 par_10_0
  have h := AllOk_join h (checkBlocks_allOk 5 15617 256 par_10_1)
  have h := AllOk_join h (checkBlocks_allOk 5 15873 255 par_10_2)
  exact h
private theorem par_11_0 : checkBlocks (checkParStream 11) orbRayBlk 5 16129 256 = true := rfl
private theorem par_11_1 : checkBlocks (checkParStream 11) orbRayBlk 5 16385 256 = true := rfl
private theorem par_11_2 : checkBlocks (checkParStream 11) orbRayBlk 5 16641 255 = true := rfl
theorem orbPar_ok_11 : AllOk (fun i => checkParStream 11 i (orbRay i) = true) 16129 16896 := by
  have h := checkBlocks_allOk 5 16129 256 par_11_0
  have h := AllOk_join h (checkBlocks_allOk 5 16385 256 par_11_1)
  have h := AllOk_join h (checkBlocks_allOk 5 16641 255 par_11_2)
  exact h
private theorem par_12_0 : checkBlocks (checkParStream 12) orbRayBlk 5 16897 256 = true := rfl
private theorem par_12_1 : checkBlocks (checkParStream 12) orbRayBlk 5 17153 256 = true := rfl
private theorem par_12_2 : checkBlocks (checkParStream 12) orbRayBlk 5 17409 255 = true := rfl
theorem orbPar_ok_12 : AllOk (fun i => checkParStream 12 i (orbRay i) = true) 16897 17664 := by
  have h := checkBlocks_allOk 5 16897 256 par_12_0
  have h := AllOk_join h (checkBlocks_allOk 5 17153 256 par_12_1)
  have h := AllOk_join h (checkBlocks_allOk 5 17409 255 par_12_2)
  exact h
private theorem par_13_0 : checkBlocks (checkParStream 13) orbRayBlk 5 17665 256 = true := rfl
private theorem par_13_1 : checkBlocks (checkParStream 13) orbRayBlk 5 17921 256 = true := rfl
private theorem par_13_2 : checkBlocks (checkParStream 13) orbRayBlk 5 18177 255 = true := rfl
theorem orbPar_ok_13 : AllOk (fun i => checkParStream 13 i (orbRay i) = true) 17665 18432 := by
  have h := checkBlocks_allOk 5 17665 256 par_13_0
  have h := AllOk_join h (checkBlocks_allOk 5 17921 256 par_13_1)
  have h := AllOk_join h (checkBlocks_allOk 5 18177 255 par_13_2)
  exact h
private theorem par_14_0 : checkBlocks (checkParStream 14) orbRayBlk 5 18433 256 = true := rfl
private theorem par_14_1 : checkBlocks (checkParStream 14) orbRayBlk 5 18689 256 = true := rfl
private theorem par_14_2 : checkBlocks (checkParStream 14) orbRayBlk 5 18945 255 = true := rfl
theorem orbPar_ok_14 : AllOk (fun i => checkParStream 14 i (orbRay i) = true) 18433 19200 := by
  have h := checkBlocks_allOk 5 18433 256 par_14_0
  have h := AllOk_join h (checkBlocks_allOk 5 18689 256 par_14_1)
  have h := AllOk_join h (checkBlocks_allOk 5 18945 255 par_14_2)
  exact h
private theorem par_15_0 : checkBlocks (checkParStream 15) orbRayBlk 5 19201 256 = true := rfl
private theorem par_15_1 : checkBlocks (checkParStream 15) orbRayBlk 5 19457 256 = true := rfl
private theorem par_15_2 : checkBlocks (checkParStream 15) orbRayBlk 5 19713 255 = true := rfl
theorem orbPar_ok_15 : AllOk (fun i => checkParStream 15 i (orbRay i) = true) 19201 19968 := by
  have h := checkBlocks_allOk 5 19201 256 par_15_0
  have h := AllOk_join h (checkBlocks_allOk 5 19457 256 par_15_1)
  have h := AllOk_join h (checkBlocks_allOk 5 19713 255 par_15_2)
  exact h
private theorem par_16_0 : checkBlocks (checkParStream 16) orbRayBlk 5 19969 256 = true := rfl
private theorem par_16_1 : checkBlocks (checkParStream 16) orbRayBlk 5 20225 256 = true := rfl
private theorem par_16_2 : checkBlocks (checkParStream 16) orbRayBlk 5 20481 255 = true := rfl
theorem orbPar_ok_16 : AllOk (fun i => checkParStream 16 i (orbRay i) = true) 19969 20736 := by
  have h := checkBlocks_allOk 5 19969 256 par_16_0
  have h := AllOk_join h (checkBlocks_allOk 5 20225 256 par_16_1)
  have h := AllOk_join h (checkBlocks_allOk 5 20481 255 par_16_2)
  exact h
private theorem par_17_0 : checkBlocks (checkParStream 17) orbRayBlk 5 20737 256 = true := rfl
private theorem par_17_1 : checkBlocks (checkParStream 17) orbRayBlk 5 20993 256 = true := rfl
private theorem par_17_2 : checkBlocks (checkParStream 17) orbRayBlk 5 21249 255 = true := rfl
theorem orbPar_ok_17 : AllOk (fun i => checkParStream 17 i (orbRay i) = true) 20737 21504 := by
  have h := checkBlocks_allOk 5 20737 256 par_17_0
  have h := AllOk_join h (checkBlocks_allOk 5 20993 256 par_17_1)
  have h := AllOk_join h (checkBlocks_allOk 5 21249 255 par_17_2)
  exact h
private theorem par_18_0 : checkBlocks (checkParStream 18) orbRayBlk 5 21505 256 = true := rfl
private theorem par_18_1 : checkBlocks (checkParStream 18) orbRayBlk 5 21761 256 = true := rfl
private theorem par_18_2 : checkBlocks (checkParStream 18) orbRayBlk 5 22017 255 = true := rfl
theorem orbPar_ok_18 : AllOk (fun i => checkParStream 18 i (orbRay i) = true) 21505 22272 := by
  have h := checkBlocks_allOk 5 21505 256 par_18_0
  have h := AllOk_join h (checkBlocks_allOk 5 21761 256 par_18_1)
  have h := AllOk_join h (checkBlocks_allOk 5 22017 255 par_18_2)
  exact h
private theorem par_19_0 : checkBlocks (checkParStream 19) orbRayBlk 5 22273 256 = true := rfl
private theorem par_19_1 : checkBlocks (checkParStream 19) orbRayBlk 5 22529 256 = true := rfl
private theorem par_19_2 : checkBlocks (checkParStream 19) orbRayBlk 5 22785 255 = true := rfl
theorem orbPar_ok_19 : AllOk (fun i => checkParStream 19 i (orbRay i) = true) 22273 23040 := by
  have h := checkBlocks_allOk 5 22273 256 par_19_0
  have h := AllOk_join h (checkBlocks_allOk 5 22529 256 par_19_1)
  have h := AllOk_join h (checkBlocks_allOk 5 22785 255 par_19_2)
  exact h
private theorem par_20_0 : checkBlocks (checkParStream 20) orbRayBlk 5 23041 256 = true := rfl
private theorem par_20_1 : checkBlocks (checkParStream 20) orbRayBlk 5 23297 256 = true := rfl
private theorem par_20_2 : checkBlocks (checkParStream 20) orbRayBlk 5 23553 255 = true := rfl
theorem orbPar_ok_20 : AllOk (fun i => checkParStream 20 i (orbRay i) = true) 23041 23808 := by
  have h := checkBlocks_allOk 5 23041 256 par_20_0
  have h := AllOk_join h (checkBlocks_allOk 5 23297 256 par_20_1)
  have h := AllOk_join h (checkBlocks_allOk 5 23553 255 par_20_2)
  exact h
private theorem par_21_0 : checkBlocks (checkParStream 21) orbRayBlk 5 23809 256 = true := rfl
private theorem par_21_1 : checkBlocks (checkParStream 21) orbRayBlk 5 24065 256 = true := rfl
private theorem par_21_2 : checkBlocks (checkParStream 21) orbRayBlk 5 24321 255 = true := rfl
theorem orbPar_ok_21 : AllOk (fun i => checkParStream 21 i (orbRay i) = true) 23809 24576 := by
  have h := checkBlocks_allOk 5 23809 256 par_21_0
  have h := AllOk_join h (checkBlocks_allOk 5 24065 256 par_21_1)
  have h := AllOk_join h (checkBlocks_allOk 5 24321 255 par_21_2)
  exact h
private theorem par_22_0 : checkBlocks (checkParStream 22) orbRayBlk 5 24577 256 = true := rfl
private theorem par_22_1 : checkBlocks (checkParStream 22) orbRayBlk 5 24833 256 = true := rfl
private theorem par_22_2 : checkBlocks (checkParStream 22) orbRayBlk 5 25089 255 = true := rfl
theorem orbPar_ok_22 : AllOk (fun i => checkParStream 22 i (orbRay i) = true) 24577 25344 := by
  have h := checkBlocks_allOk 5 24577 256 par_22_0
  have h := AllOk_join h (checkBlocks_allOk 5 24833 256 par_22_1)
  have h := AllOk_join h (checkBlocks_allOk 5 25089 255 par_22_2)
  exact h
private theorem par_23_0 : checkBlocks (checkParStream 23) orbRayBlk 5 25345 256 = true := rfl
private theorem par_23_1 : checkBlocks (checkParStream 23) orbRayBlk 5 25601 127 = true := rfl
theorem orbPar_ok_23 : AllOk (fun i => checkParStream 23 i (orbRay i) = true) 25345 25728 := by
  have h := checkBlocks_allOk 5 25345 256 par_23_0
  have h := AllOk_join h (checkBlocks_allOk 5 25601 127 par_23_1)
  exact h
private theorem par_24_0 : checkBlocks (checkParStream 24) orbRayBlk 5 25729 256 = true := rfl
private theorem par_24_1 : checkBlocks (checkParStream 24) orbRayBlk 5 25985 127 = true := rfl
theorem orbPar_ok_24 : AllOk (fun i => checkParStream 24 i (orbRay i) = true) 25729 26112 := by
  have h := checkBlocks_allOk 5 25729 256 par_24_0
  have h := AllOk_join h (checkBlocks_allOk 5 25985 127 par_24_1)
  exact h
private theorem par_25_0 : checkBlocks (checkParStream 25) orbRayBlk 5 26113 256 = true := rfl
private theorem par_25_1 : checkBlocks (checkParStream 25) orbRayBlk 5 26369 127 = true := rfl
theorem orbPar_ok_25 : AllOk (fun i => checkParStream 25 i (orbRay i) = true) 26113 26496 := by
  have h := checkBlocks_allOk 5 26113 256 par_25_0
  have h := AllOk_join h (checkBlocks_allOk 5 26369 127 par_25_1)
  exact h
private theorem par_26_0 : checkBlocks (checkParStream 26) orbRayBlk 5 26497 256 = true := rfl
private theorem par_26_1 : checkBlocks (checkParStream 26) orbRayBlk 5 26753 127 = true := rfl
theorem orbPar_ok_26 : AllOk (fun i => checkParStream 26 i (orbRay i) = true) 26497 26880 := by
  have h := checkBlocks_allOk 5 26497 256 par_26_0
  have h := AllOk_join h (checkBlocks_allOk 5 26753 127 par_26_1)
  exact h
private theorem par_27_0 : checkBlocks (checkParStream 27) orbRayBlk 5 26881 256 = true := rfl
private theorem par_27_1 : checkBlocks (checkParStream 27) orbRayBlk 5 27137 127 = true := rfl
theorem orbPar_ok_27 : AllOk (fun i => checkParStream 27 i (orbRay i) = true) 26881 27264 := by
  have h := checkBlocks_allOk 5 26881 256 par_27_0
  have h := AllOk_join h (checkBlocks_allOk 5 27137 127 par_27_1)
  exact h
private theorem par_28_0 : checkBlocks (checkParStream 28) orbRayBlk 5 27265 256 = true := rfl
private theorem par_28_1 : checkBlocks (checkParStream 28) orbRayBlk 5 27521 127 = true := rfl
theorem orbPar_ok_28 : AllOk (fun i => checkParStream 28 i (orbRay i) = true) 27265 27648 := by
  have h := checkBlocks_allOk 5 27265 256 par_28_0
  have h := AllOk_join h (checkBlocks_allOk 5 27521 127 par_28_1)
  exact h
private theorem par_29_0 : checkBlocks (checkParStream 29) orbRayBlk 5 27649 256 = true := rfl
private theorem par_29_1 : checkBlocks (checkParStream 29) orbRayBlk 5 27905 127 = true := rfl
theorem orbPar_ok_29 : AllOk (fun i => checkParStream 29 i (orbRay i) = true) 27649 28032 := by
  have h := checkBlocks_allOk 5 27649 256 par_29_0
  have h := AllOk_join h (checkBlocks_allOk 5 27905 127 par_29_1)
  exact h
private theorem par_30_0 : checkBlocks (checkParStream 30) orbRayBlk 5 28033 256 = true := rfl
private theorem par_30_1 : checkBlocks (checkParStream 30) orbRayBlk 5 28289 127 = true := rfl
theorem orbPar_ok_30 : AllOk (fun i => checkParStream 30 i (orbRay i) = true) 28033 28416 := by
  have h := checkBlocks_allOk 5 28033 256 par_30_0
  have h := AllOk_join h (checkBlocks_allOk 5 28289 127 par_30_1)
  exact h
private theorem par_31_0 : checkBlocks (checkParStream 31) orbRayBlk 5 28417 256 = true := rfl
private theorem par_31_1 : checkBlocks (checkParStream 31) orbRayBlk 5 28673 127 = true := rfl
theorem orbPar_ok_31 : AllOk (fun i => checkParStream 31 i (orbRay i) = true) 28417 28800 := by
  have h := checkBlocks_allOk 5 28417 256 par_31_0
  have h := AllOk_join h (checkBlocks_allOk 5 28673 127 par_31_1)
  exact h
private theorem par_32_0 : checkBlocks (checkParStream 32) orbRayBlk 5 28801 256 = true := rfl
private theorem par_32_1 : checkBlocks (checkParStream 32) orbRayBlk 5 29057 127 = true := rfl
theorem orbPar_ok_32 : AllOk (fun i => checkParStream 32 i (orbRay i) = true) 28801 29184 := by
  have h := checkBlocks_allOk 5 28801 256 par_32_0
  have h := AllOk_join h (checkBlocks_allOk 5 29057 127 par_32_1)
  exact h
private theorem par_33_0 : checkBlocks (checkParStream 33) orbRayBlk 5 29185 256 = true := rfl
private theorem par_33_1 : checkBlocks (checkParStream 33) orbRayBlk 5 29441 127 = true := rfl
theorem orbPar_ok_33 : AllOk (fun i => checkParStream 33 i (orbRay i) = true) 29185 29568 := by
  have h := checkBlocks_allOk 5 29185 256 par_33_0
  have h := AllOk_join h (checkBlocks_allOk 5 29441 127 par_33_1)
  exact h
private theorem par_34_0 : checkBlocks (checkParStream 34) orbRayBlk 5 29569 256 = true := rfl
private theorem par_34_1 : checkBlocks (checkParStream 34) orbRayBlk 5 29825 127 = true := rfl
theorem orbPar_ok_34 : AllOk (fun i => checkParStream 34 i (orbRay i) = true) 29569 29952 := by
  have h := checkBlocks_allOk 5 29569 256 par_34_0
  have h := AllOk_join h (checkBlocks_allOk 5 29825 127 par_34_1)
  exact h
private theorem par_35_0 : checkBlocks (checkParStream 35) orbRayBlk 5 29953 256 = true := rfl
private theorem par_35_1 : checkBlocks (checkParStream 35) orbRayBlk 5 30209 127 = true := rfl
theorem orbPar_ok_35 : AllOk (fun i => checkParStream 35 i (orbRay i) = true) 29953 30336 := by
  have h := checkBlocks_allOk 5 29953 256 par_35_0
  have h := AllOk_join h (checkBlocks_allOk 5 30209 127 par_35_1)
  exact h
private theorem par_36_0 : checkBlocks (checkParStream 36) orbRayBlk 5 30337 255 = true := rfl
theorem orbPar_ok_36 : AllOk (fun i => checkParStream 36 i (orbRay i) = true) 30337 30592 := by
  have h := checkBlocks_allOk 5 30337 255 par_36_0
  exact h
private theorem par_37_0 : checkBlocks (checkParStream 37) orbRayBlk 5 30593 255 = true := rfl
theorem orbPar_ok_37 : AllOk (fun i => checkParStream 37 i (orbRay i) = true) 30593 30848 := by
  have h := checkBlocks_allOk 5 30593 255 par_37_0
  exact h
private theorem par_38_0 : checkBlocks (checkParStream 38) orbRayBlk 5 30849 255 = true := rfl
theorem orbPar_ok_38 : AllOk (fun i => checkParStream 38 i (orbRay i) = true) 30849 31104 := by
  have h := checkBlocks_allOk 5 30849 255 par_38_0
  exact h
private theorem par_39_0 : checkBlocks (checkParStream 39) orbRayBlk 5 31105 255 = true := rfl
theorem orbPar_ok_39 : AllOk (fun i => checkParStream 39 i (orbRay i) = true) 31105 31360 := by
  have h := checkBlocks_allOk 5 31105 255 par_39_0
  exact h
private theorem par_40_0 : checkBlocks (checkParStream 40) orbRayBlk 5 31361 255 = true := rfl
theorem orbPar_ok_40 : AllOk (fun i => checkParStream 40 i (orbRay i) = true) 31361 31616 := by
  have h := checkBlocks_allOk 5 31361 255 par_40_0
  exact h
private theorem par_41_0 : checkBlocks (checkParStream 41) orbRayBlk 5 31617 255 = true := rfl
theorem orbPar_ok_41 : AllOk (fun i => checkParStream 41 i (orbRay i) = true) 31617 31872 := by
  have h := checkBlocks_allOk 5 31617 255 par_41_0
  exact h
private theorem par_42_0 : checkBlocks (checkParStream 42) orbRayBlk 5 31873 255 = true := rfl
theorem orbPar_ok_42 : AllOk (fun i => checkParStream 42 i (orbRay i) = true) 31873 32128 := by
  have h := checkBlocks_allOk 5 31873 255 par_42_0
  exact h
private theorem par_43_0 : checkBlocks (checkParStream 43) orbRayBlk 5 32129 191 = true := rfl
theorem orbPar_ok_43 : AllOk (fun i => checkParStream 43 i (orbRay i) = true) 32129 32320 := by
  have h := checkBlocks_allOk 5 32129 191 par_43_0
  exact h
private theorem par_44_0 : checkBlocks (checkParStream 44) orbRayBlk 5 32321 191 = true := rfl
theorem orbPar_ok_44 : AllOk (fun i => checkParStream 44 i (orbRay i) = true) 32321 32512 := by
  have h := checkBlocks_allOk 5 32321 191 par_44_0
  exact h
private theorem par_45_0 : checkBlocks (checkParStream 45) orbRayBlk 5 32513 191 = true := rfl
theorem orbPar_ok_45 : AllOk (fun i => checkParStream 45 i (orbRay i) = true) 32513 32704 := by
  have h := checkBlocks_allOk 5 32513 191 par_45_0
  exact h
private theorem par_46_0 : checkBlocks (checkParStream 46) orbRayBlk 5 32705 191 = true := rfl
theorem orbPar_ok_46 : AllOk (fun i => checkParStream 46 i (orbRay i) = true) 32705 32896 := by
  have h := checkBlocks_allOk 5 32705 191 par_46_0
  exact h
private theorem par_47_0 : checkBlocks (checkParStream 47) orbRayBlk 5 32897 191 = true := rfl
theorem orbPar_ok_47 : AllOk (fun i => checkParStream 47 i (orbRay i) = true) 32897 33088 := by
  have h := checkBlocks_allOk 5 32897 191 par_47_0
  exact h
private theorem par_48_0 : checkBlocks (checkParStream 48) orbRayBlk 5 33089 191 = true := rfl
theorem orbPar_ok_48 : AllOk (fun i => checkParStream 48 i (orbRay i) = true) 33089 33280 := by
  have h := checkBlocks_allOk 5 33089 191 par_48_0
  exact h
private theorem par_49_0 : checkBlocks (checkParStream 49) orbRayBlk 5 33281 191 = true := rfl
theorem orbPar_ok_49 : AllOk (fun i => checkParStream 49 i (orbRay i) = true) 33281 33472 := by
  have h := checkBlocks_allOk 5 33281 191 par_49_0
  exact h
private theorem par_50_0 : checkBlocks (checkParStream 50) orbRayBlk 5 33473 191 = true := rfl
theorem orbPar_ok_50 : AllOk (fun i => checkParStream 50 i (orbRay i) = true) 33473 33664 := by
  have h := checkBlocks_allOk 5 33473 191 par_50_0
  exact h
private theorem par_51_0 : checkBlocks (checkParStream 51) orbRayBlk 5 33665 191 = true := rfl
theorem orbPar_ok_51 : AllOk (fun i => checkParStream 51 i (orbRay i) = true) 33665 33856 := by
  have h := checkBlocks_allOk 5 33665 191 par_51_0
  exact h
private theorem par_52_0 : checkBlocks (checkParStream 52) orbRayBlk 5 33857 191 = true := rfl
theorem orbPar_ok_52 : AllOk (fun i => checkParStream 52 i (orbRay i) = true) 33857 34048 := by
  have h := checkBlocks_allOk 5 33857 191 par_52_0
  exact h
private theorem par_53_0 : checkBlocks (checkParStream 53) orbRayBlk 5 34049 191 = true := rfl
theorem orbPar_ok_53 : AllOk (fun i => checkParStream 53 i (orbRay i) = true) 34049 34240 := by
  have h := checkBlocks_allOk 5 34049 191 par_53_0
  exact h
private theorem par_54_0 : checkBlocks (checkParStream 54) orbRayBlk 5 34241 191 = true := rfl
theorem orbPar_ok_54 : AllOk (fun i => checkParStream 54 i (orbRay i) = true) 34241 34432 := by
  have h := checkBlocks_allOk 5 34241 191 par_54_0
  exact h
private theorem par_55_0 : checkBlocks (checkParStream 55) orbRayBlk 5 34433 191 = true := rfl
theorem orbPar_ok_55 : AllOk (fun i => checkParStream 55 i (orbRay i) = true) 34433 34624 := by
  have h := checkBlocks_allOk 5 34433 191 par_55_0
  exact h
private theorem par_56_0 : checkBlocks (checkParStream 56) orbRayBlk 5 34625 191 = true := rfl
theorem orbPar_ok_56 : AllOk (fun i => checkParStream 56 i (orbRay i) = true) 34625 34816 := by
  have h := checkBlocks_allOk 5 34625 191 par_56_0
  exact h
private theorem par_57_0 : checkBlocks (checkParStream 57) orbRayBlk 5 34817 191 = true := rfl
theorem orbPar_ok_57 : AllOk (fun i => checkParStream 57 i (orbRay i) = true) 34817 35008 := by
  have h := checkBlocks_allOk 5 34817 191 par_57_0
  exact h
private theorem par_58_0 : checkBlocks (checkParStream 58) orbRayBlk 5 35009 127 = true := rfl
theorem orbPar_ok_58 : AllOk (fun i => checkParStream 58 i (orbRay i) = true) 35009 35136 := by
  have h := checkBlocks_allOk 5 35009 127 par_58_0
  exact h
private theorem par_59_0 : checkBlocks (checkParStream 59) orbRayBlk 5 35137 127 = true := rfl
theorem orbPar_ok_59 : AllOk (fun i => checkParStream 59 i (orbRay i) = true) 35137 35264 := by
  have h := checkBlocks_allOk 5 35137 127 par_59_0
  exact h
private theorem par_60_0 : checkBlocks (checkParStream 60) orbRayBlk 5 35265 127 = true := rfl
theorem orbPar_ok_60 : AllOk (fun i => checkParStream 60 i (orbRay i) = true) 35265 35392 := by
  have h := checkBlocks_allOk 5 35265 127 par_60_0
  exact h
private theorem par_61_0 : checkBlocks (checkParStream 61) orbRayBlk 5 35393 95 = true := rfl
theorem orbPar_ok_61 : AllOk (fun i => checkParStream 61 i (orbRay i) = true) 35393 35488 := by
  have h := checkBlocks_allOk 5 35393 95 par_61_0
  exact h
private theorem par_62_0 : checkBlocks (checkParStream 62) orbRayBlk 5 35489 95 = true := rfl
theorem orbPar_ok_62 : AllOk (fun i => checkParStream 62 i (orbRay i) = true) 35489 35584 := by
  have h := checkBlocks_allOk 5 35489 95 par_62_0
  exact h
private theorem par_63_0 : checkBlocks (checkParStream 63) orbRayBlk 5 35585 95 = true := rfl
theorem orbPar_ok_63 : AllOk (fun i => checkParStream 63 i (orbRay i) = true) 35585 35680 := by
  have h := checkBlocks_allOk 5 35585 95 par_63_0
  exact h
private theorem par_64_0 : checkBlocks (checkParStream 64) orbRayBlk 5 35681 95 = true := rfl
theorem orbPar_ok_64 : AllOk (fun i => checkParStream 64 i (orbRay i) = true) 35681 35776 := by
  have h := checkBlocks_allOk 5 35681 95 par_64_0
  exact h
private theorem par_65_0 : checkBlocks (checkParStream 65) orbRayBlk 5 35777 95 = true := rfl
theorem orbPar_ok_65 : AllOk (fun i => checkParStream 65 i (orbRay i) = true) 35777 35872 := by
  have h := checkBlocks_allOk 5 35777 95 par_65_0
  exact h
private theorem par_66_0 : checkBlocks (checkParStream 66) orbRayBlk 5 35873 95 = true := rfl
theorem orbPar_ok_66 : AllOk (fun i => checkParStream 66 i (orbRay i) = true) 35873 35968 := by
  have h := checkBlocks_allOk 5 35873 95 par_66_0
  exact h
private theorem par_67_0 : checkBlocks (checkParStream 67) orbRayBlk 5 35969 63 = true := rfl
theorem orbPar_ok_67 : AllOk (fun i => checkParStream 67 i (orbRay i) = true) 35969 36032 := by
  have h := checkBlocks_allOk 5 35969 63 par_67_0
  exact h
private theorem par_68_0 : checkBlocks (checkParStream 68) orbRayBlk 5 36033 63 = true := rfl
theorem orbPar_ok_68 : AllOk (fun i => checkParStream 68 i (orbRay i) = true) 36033 36096 := by
  have h := checkBlocks_allOk 5 36033 63 par_68_0
  exact h
private theorem par_69_0 : checkBlocks (checkParStream 69) orbRayBlk 5 36097 47 = true := rfl
theorem orbPar_ok_69 : AllOk (fun i => checkParStream 69 i (orbRay i) = true) 36097 36144 := by
  have h := checkBlocks_allOk 5 36097 47 par_69_0
  exact h
private theorem par_70_0 : checkBlocks (checkParStream 70) orbRayBlk 5 36145 47 = true := rfl
theorem orbPar_ok_70 : AllOk (fun i => checkParStream 70 i (orbRay i) = true) 36145 36192 := by
  have h := checkBlocks_allOk 5 36145 47 par_70_0
  exact h
private theorem par_71_0 : checkBlocks (checkParStream 71) orbRayBlk 5 36193 47 = true := rfl
theorem orbPar_ok_71 : AllOk (fun i => checkParStream 71 i (orbRay i) = true) 36193 36240 := by
  have h := checkBlocks_allOk 5 36193 47 par_71_0
  exact h
private theorem par_72_0 : checkBlocks (checkParStream 72) orbRayBlk 5 36241 47 = true := rfl
theorem orbPar_ok_72 : AllOk (fun i => checkParStream 72 i (orbRay i) = true) 36241 36288 := by
  have h := checkBlocks_allOk 5 36241 47 par_72_0
  exact h
private theorem par_73_0 : checkBlocks (checkParStream 73) orbRayBlk 5 36289 47 = true := rfl
theorem orbPar_ok_73 : AllOk (fun i => checkParStream 73 i (orbRay i) = true) 36289 36336 := by
  have h := checkBlocks_allOk 5 36289 47 par_73_0
  exact h
private theorem par_74_0 : checkBlocks (checkParStream 74) orbRayBlk 5 36337 47 = true := rfl
theorem orbPar_ok_74 : AllOk (fun i => checkParStream 74 i (orbRay i) = true) 36337 36384 := by
  have h := checkBlocks_allOk 5 36337 47 par_74_0
  exact h
private theorem par_75_0 : checkBlocks (checkParStream 75) orbRayBlk 5 36385 47 = true := rfl
theorem orbPar_ok_75 : AllOk (fun i => checkParStream 75 i (orbRay i) = true) 36385 36432 := by
  have h := checkBlocks_allOk 5 36385 47 par_75_0
  exact h
private theorem par_76_0 : checkBlocks (checkParStream 76) orbRayBlk 5 36433 47 = true := rfl
theorem orbPar_ok_76 : AllOk (fun i => checkParStream 76 i (orbRay i) = true) 36433 36480 := by
  have h := checkBlocks_allOk 5 36433 47 par_76_0
  exact h
private theorem par_77_0 : checkBlocks (checkParStream 77) orbRayBlk 5 36481 23 = true := rfl
theorem orbPar_ok_77 : AllOk (fun i => checkParStream 77 i (orbRay i) = true) 36481 36504 := by
  have h := checkBlocks_allOk 5 36481 23 par_77_0
  exact h
private theorem par_78_0 : checkBlocks (checkParStream 78) orbRayBlk 5 36505 23 = true := rfl
theorem orbPar_ok_78 : AllOk (fun i => checkParStream 78 i (orbRay i) = true) 36505 36528 := by
  have h := checkBlocks_allOk 5 36505 23 par_78_0
  exact h
private theorem par_79_0 : checkBlocks (checkParStream 79) orbRayBlk 5 36529 23 = true := rfl
theorem orbPar_ok_79 : AllOk (fun i => checkParStream 79 i (orbRay i) = true) 36529 36552 := by
  have h := checkBlocks_allOk 5 36529 23 par_79_0
  exact h
private theorem par_80_0 : checkBlocks (checkParStream 80) orbRayBlk 5 36553 15 = true := rfl
theorem orbPar_ok_80 : AllOk (fun i => checkParStream 80 i (orbRay i) = true) 36553 36568 := by
  have h := checkBlocks_allOk 5 36553 15 par_80_0
  exact h
private theorem par_81_0 : checkBlocks (checkParStream 81) orbRayBlk 5 36569 11 = true := rfl
theorem orbPar_ok_81 : AllOk (fun i => checkParStream 81 i (orbRay i) = true) 36569 36580 := by
  have h := checkBlocks_allOk 5 36569 11 par_81_0
  exact h
private theorem par_82_0 : checkBlocks (checkParStream 82) orbRayBlk 5 36581 7 = true := rfl
theorem orbPar_ok_82 : AllOk (fun i => checkParStream 82 i (orbRay i) = true) 36581 36588 := by
  have h := checkBlocks_allOk 5 36581 7 par_82_0
  exact h
private theorem par_83_0 : checkBlocks (checkParStream 83) orbRayBlk 5 36589 7 = true := rfl
theorem orbPar_ok_83 : AllOk (fun i => checkParStream 83 i (orbRay i) = true) 36589 36596 := by
  have h := checkBlocks_allOk 5 36589 7 par_83_0
  exact h

end Wirkung.StabilizerRankT5.Peel
