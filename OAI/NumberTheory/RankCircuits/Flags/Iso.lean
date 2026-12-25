-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality (Rich). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Gates
public import OAI.NumberTheory.RankCircuits.Flags.Hinge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Pt
variable (X Y Z : V.Pt)

/-- Embeddings preserving distances preserve affine segments, by this uniqueness. -/
theorem eq_seg {t : g.R} (p : 0 ≤ t) (q : t ≤ 1)
    (x : X.d Z ≤ t * X.d Y) (y : Y.d Z ≤ (1-t) * X.d Y) : Z = X.seg Y t := by
  have u := pow_le_pow_left₀ (d_nonneg ..) x 2
  have v := pow_le_pow_left₀ (d_nonneg ..) y 2
  symm
  rw [← d_eq_zero]
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := d (seg X Y t) Z
   have qq3 := @Scale.instIsStrictOrderedRingR g
   let qq4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := qq3 }
   let qq5 := Cash.Proof.pre t 1 Cash.Proof.eps
   have qq6 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 t) qq6
   have qq8 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
   have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) qq4) qq7 qq8
   have qq10 := @Cash.Proof.certify _ qq4 Cash.Proof.Kind.ge _ _ _ qq9 q
   have qq11 := @Cash.Proof.epsL (Scale.R g) qq4 (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps)
   have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq11) rfl
   have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 t) (@Cash.Proof.normAtom (Scale.R g) qq4 (d X Y)) qq12
   have qq14 := Cash.Proof.preB (d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq4 Cash.Proof.eps)
   have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 qq14) rfl
   have qq16 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ qq13) qq15
   have qq17 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 (d X Z))
   have qq18 := Cash.Proof.preB (d X Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq4 Cash.Proof.eps)
   have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq18 rfl
   let qq20 := Cash.Proof.pre (d X Z) 2 Cash.Proof.eps
   have qq21 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq22 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ qq17 qq19) qq21
   have qq23 := Cash.Proof.normSub _ _ _ _ _ qq16 qq22 (@Cash.Proof.ajs _ _ _ _)
   have qq24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq23 u
   have qq25 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq4 qq20)
   have qq26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq25 rfl
   let qq27 := Cash.Proof.pre (d X Y) 2 Cash.Proof.eps
   have qq28 := Cash.Proof.preB t _ _ _ 1 2 (@Cash.Proof.epsL (Scale.R g) qq4 qq27)
   have qq29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq28 rfl
   have qq30 := Cash.Proof.mulR _ _ _ _ _ _ qq26 qq29 (@Cash.Proof.ajs _ _ _ _)
   have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq4 qq20) rfl
   let qq32 := Cash.Proof.pre t 2 qq27
   have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq4 qq32) rfl
   have qq34 := Cash.Proof.mulR _ _ _ _ _ _ qq31 qq33 (@Cash.Proof.aj _ _ _ _)
   let qq35 := Cash.Proof.pre t 3 qq27
   let qq36 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq35
   have qq37 := @Cash.Proof.ajs (Scale.R g) qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq20) qq36
   let qq38 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq32
   let qq39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 qq20)
   have qq40 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.node qq36 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq20)) (Cash.Proof.node qq38 qq39)
   have qq41 := Cash.Proof.both _ _ _ _ _ _ _ qq37 (@Cash.Proof.aj (Scale.R g) qq4 qq38 qq39) qq40
   have qq42 := Cash.Proof.hmul _ _ _ _ _ qq10 qq24 (Cash.Proof.mulL _ _ _ _ _ _ qq34 qq30 qq41)
   have qq43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) qq4) (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)
   have qq44 := @Cash.Proof.azr (Scale.R g) qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
   have qq45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 t) qq43 qq44
   have qq46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq45 p
   have qq47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq11 rfl
   have qq48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq11) rfl
   have qq49 := Cash.Proof.mulL _ _ _ _ _ _ qq47 qq48 (@Cash.Proof.ajs _ _ _ _)
   have qq50 := Cash.Proof.normMul _ _ _ _ _ qq9 (@Cash.Proof.normAtom (Scale.R g) qq4 (d X Y)) qq49
   have qq51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 qq14) rfl
   have qq52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq14) rfl
   have qq53 := Cash.Proof.mulR _ _ _ _ _ _ qq51 qq52 (@Cash.Proof.ajs _ _ qq38 _)
   have qq54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 qq14) rfl
   have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
   have qq56 := Cash.Proof.mulR _ _ _ _ _ _ qq54 qq55 (@Cash.Proof.aj _ _ _ _)
   let qq57 := Cash.Proof.pre t 1 qq27
   have qq58 := @Cash.Proof.aLeaf (Scale.R g) qq4 qq57 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq59 := @Cash.Proof.aj (Scale.R g) qq4 qq38 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq27)
   have qq60 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq57) (Cash.Proof.node qq38 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq27))
   have qq61 := Cash.Proof.mulL _ _ _ _ _ _ qq53 qq56 (Cash.Proof.both _ _ _ _ _ _ _ qq58 qq59 qq60)
   have qq62 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ qq50) qq61
   have qq63 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 (d Y Z))
   have qq64 := Cash.Proof.preB (d Y Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq4 Cash.Proof.eps)
   have qq65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq64 rfl
   let qq66 := Cash.Proof.pre (d Y Z) 2 Cash.Proof.eps
   have qq67 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq68 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ qq63 qq65) qq67
   have qq69 := Cash.Proof.normSub _ _ _ _ _ qq62 qq68 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ qq38 _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ qq38 _)) (@Cash.Proof.aj _ _ _ _))
   have qq70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq69 v
   have qq71 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq4 qq57) rfl
   have qq72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq4 qq32) rfl
   have qq73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq4 qq66) rfl
   have qq74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) qq4 qq27) rfl
   have qq75 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq66) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq27)
   have qq76 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq32) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ qq66) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq27))
   have qq77 := Cash.Proof.mulL _ _ _ _ _ _ qq72 (Cash.Proof.mulL _ _ _ _ _ _ qq73 qq74 qq75) qq76
   have qq78 := Cash.Proof.mulL _ _ _ _ _ _ qq71 qq77 (@Cash.Proof.aj _ _ _ _)
   have qq79 := Cash.Proof.hmul _ _ _ _ _ qq70 (@Cash.Proof.hpos (Scale.R g) qq4 (⟨1, 0, 1⟩) rfl) qq78
   have qq80 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq4 qq27)
   have qq81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq80 rfl
   have qq82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq28 rfl
   have qq83 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq4 qq66)
   have qq84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq83 rfl
   have qq85 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq4 qq27)
   have qq86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq85 rfl
   have qq87 := Cash.Proof.mulR _ _ _ _ _ _ qq84 qq86 (@Cash.Proof.ajs _ _ _ _)
   have qq88 := Cash.Proof.mulR _ _ _ _ _ _ qq82 qq87 (@Cash.Proof.aj _ _ _ _)
   have qq89 := Cash.Proof.mulR _ _ _ _ _ _ qq81 qq88 (@Cash.Proof.ajs _ _ _ _)
   have qq90 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ qq46 qq79 qq89
   have qq91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq4 qq35) rfl
   have qq92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq4 qq57) rfl
   let qq93 := Cash.Proof.pre t 1 qq66
   have qq94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq4 qq93) rfl
   have qq95 := Cash.Proof.mulL _ _ _ _ _ _ qq92 qq94 (@Cash.Proof.aj _ _ _ _)
   let qq96 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq35
   have qq97 := @Cash.Proof.aj (Scale.R g) qq4 qq96 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq57) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq93))
   have qq98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq4 qq32) rfl
   have qq99 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq91 qq95 qq97) qq98 (@Cash.Proof.aj _ _ _ _)
   have qq100 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq90 (@Cash.Proof.hpos (Scale.R g) qq4 (⟨2, 0, 0⟩) rfl) qq99
   have qq101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq4 qq20) rfl
   have qq102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq25 rfl
   have qq103 := Cash.Proof.mulL _ _ _ _ _ _ qq101 qq102 (@Cash.Proof.aj _ _ _ _)
   have qq104 := Cash.Proof.normMul _ _ _ _ _ qq9 (Cash.Proof.powDouble _ _ _ _ qq17 qq19) qq103
   have qq105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq83 rfl
   have qq106 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 t) (Cash.Proof.powDouble _ _ _ _ qq63 qq65) qq105
   let qq107 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq20
   let qq108 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq93
   let qq109 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 qq20)
   have qq110 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.node qq107 qq108) qq109
   have qq111 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) qq4 qq107 qq108) qq110
   have qq112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) qq4 qq5) rfl
   have qq113 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq4 Cash.Proof.eps)
   have qq114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq113 rfl
   have qq115 := @Cash.Proof.ajs (Scale.R g) qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
   have qq116 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 t) qq9 (Cash.Proof.mulR _ _ _ _ _ _ qq112 qq114 qq115)
   have qq117 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 (d X Y))
   have qq118 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) qq4 qq27)
   have qq119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq118 rfl
   have qq120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq85 rfl
   have qq121 := Cash.Proof.mulL _ _ _ _ _ _ qq119 qq120 (@Cash.Proof.ajs _ _ _ _)
   have qq122 := Cash.Proof.normMul _ _ _ _ _ qq116 (Cash.Proof.powDouble _ _ _ _ qq117 qq55) qq121
   have qq123 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq124 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq125 := Cash.Proof.both _ _ _ _ _ _ _ qq123 qq124 (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)
   have qq126 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq104 qq106 qq111) (Cash.Proof.normNeg _ _ _ qq122 qq125) (@Cash.Proof.both _ _ _ qq109 _ qq38 _ _ _ (@Cash.Proof.left1 _ _ qq107 qq108 _ _ _
     (@Cash.Proof.ajs _ _ qq108 _) (@Cash.Proof.aj _ _ qq107 _)) (@Cash.Proof.ajs _ _ qq109 qq38) (@Cash.Proof.aj _ _ _ _))
   let qq127 := Cash.Proof.pre qq2 2 Cash.Proof.eps
   have qq128 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq129 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.powDouble _ _ qq2 1 _ _ (@Cash.Proof.normPowOne _ _ qq2 _ (@Cash.Proof.normAtom _ _ qq2)) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preB _ _ qq2 _ _ _ 1 1 (@Cash.Proof.epsL
     (Scale.R g) qq4 Cash.Proof.eps)) rfl)) qq128
   have qq130 := Cash.Proof.normSub _ _ _ _ _ qq126 qq129 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ qq38 qq109 _ _ _ (@Cash.Proof.ajs _ _ qq109 _) (@Cash.Proof.aj _ _ qq38 _)) (@Cash.Proof.aj _ _ _ _))
   have qq131 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq130 (@d_seg_sq _ A V X Y Z _ p q)
   have qq132 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq133 := Cash.Proof.both _ _ _ _ _ _ _ qq123 qq132 (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)
   let qq134 := Cash.Proof.node qq96 qq107
   have qq135 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) qq4 qq96 qq107) qq133 (@Cash.Proof.azr (Scale.R g) qq4 qq134)
   have qq136 := @Cash.Proof.aLeaf (Scale.R g) qq4 qq32 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq137 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq32
   let qq138 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq127) qq109
   have qq139 := Cash.Proof.right0 _ _ _ _ _ qq136 (@Cash.Proof.aj (Scale.R g) qq4 qq137 qq138)
   have qq140 := @Cash.Proof.aj (Scale.R g) qq4 qq134 (Cash.Proof.node qq137 qq138)
   have qq141 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq100 qq131 (Cash.Proof.both _ _ _ _ _ _ _ qq135 qq139 qq140)
   let qq143 := Cash.Proof.pre qq2 1 Cash.Proof.eps
   have qq144 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq145 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 qq2) qq144
   let qq146 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq143
   have qq147 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) qq4) qq145 (@Cash.Proof.azl (Scale.R g) qq4 qq146)
   have qq148 := fun (qq142 : Cash.Proof.cmp Cash.Proof.Kind.gt qq2 0) => Cash.Proof.certify _ _ _ _ qq147 qq142
   have qq151 := fun (qq149 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 qq2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ qq2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 qq2) qq43 (@Cash.Proof.azr _ _ _)) qq149
   have qq154 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq143 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq155 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ qq2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 qq2) qq43 (@Cash.Proof.azr _ _ _)) (@d_nonneg g A V (seg X Y t) Z)
   have qq157 := fun (qq153 : Cash.Proof.Holds Cash.Proof.Kind.gt qq146) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq153 qq155 qq154)
   have qq158 := Cash.Proof.preB qq2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq4 Cash.Proof.eps)
   have qq159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq158 rfl
   have qq161 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq162 := @Cash.Proof.left0 (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq127) qq109 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq127) Cash.Proof.z qq109 qq161 (@Cash.Proof.azl (Scale.R g) qq4 qq109)
   have qq163 := Cash.Proof.left1 _ _ _ _ _ qq162 (@Cash.Proof.aj (Scale.R g) qq4 qq137 qq109)
   have qq164 := @Cash.Proof.aj (Scale.R g) qq4 qq134 (Cash.Proof.node qq137 qq109)
   have qq167 := fun (qq1 : ¬qq2 = 0) => have qq152 := (Or.imp qq148 qq151 (Cash.Proof.neCases _ _ _ qq1) :); have qq160 := (Cash.Proof.hmul _ _ _ _ _ (Or.resolve_left qq152 qq157) (Or.resolve_left qq152 qq157) qq159 :);
     have qq165 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq141 qq160 (Cash.Proof.left1 _ _ _ _ _ qq163 qq164) :); have qq166 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq42 qq165
     (@Cash.Proof.both _ _ _ _ qq134 _ _ _ _ (@Cash.Proof.both _ _ qq36 _ qq96 qq107 _ _ _ (@Cash.Proof.cLeaf _ _ qq35 _ _ rfl) (@Cash.Proof.cLeaf _ _ qq20 _ _ rfl) (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z))
     (@Cash.Proof.both _ _ qq38 qq39 qq137 qq109 _ _ _ (@Cash.Proof.cLeaf _ _ qq32 _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)) :);
     (Cash.Proof.hfalse qq166 :)
   exact Classical.byContradiction qq167)

theorem d_sq_join :
    X.d (X ⊔ Y) ^ 2 + Y.d (X ⊔ Y) ^ 2 = X.d Y ^ 2 := by
  (suffices q0 : ∀ (x y : Scale.R g), (x - max x y) ^ 2 + (y - max x y) ^ 2 = (x - y) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := Joint.stat_add _ (Joint.stat_d _ q1 (Joint.rep_sup _ q1 q2)) (Joint.stat_d _ q2 (Joint.rep_sup _ q1 q2))
      have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
      exact Joint.stat_eq _ q3 (Joint.stat_d _ q1 q2) (@Joint.last _ A V X Y (joint X Y) _ q6)); intro x y)
  rcases le_total x y with h|h
  · rw [max_eq_right h]; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := (x - y) ^ 2
                          let q3 := q2 + (y - y) ^ 2
                          have q5 := @Scale.instIsStrictOrderedRingR g
                          let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                          let q7 := Cash.Proof.pre y 1 Cash.Proof.eps
                          have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 y) q8
                          have q10 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                          have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 x) q9 q10
                          have q12 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                          have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                          have q14 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q7)
                          have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                          have q16 := Cash.Proof.mulR _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj _ _ _ _)
                          have q17 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q7)
                          have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                          have q19 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                          have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                          have q21 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs _ _ _ _)
                          have q22 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 2 Cash.Proof.eps))
                          have q23 := @Cash.Proof.aLeaf (Scale.R g) q6 (Cash.Proof.pre x 1 q7) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.aj _ _ _ _)
                          have q25 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ q6 _ _ q11) (Cash.Proof.mulL _ _ _ _ _ _ q16 q21 q24)
                          have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 y) q9 q8
                          have q27 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q26) (@Cash.Proof.mzl (Scale.R g) q6 Cash.Proof.z)
                          have q28 := Cash.Proof.normAdd _ _ _ _ _ q25 q27 (@Cash.Proof.azr _ _ _)
                          have q29 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q30 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre x 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                          have q32 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre x 1 q7) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                          have q34 := Cash.Proof.normSub _ _ _ _ _ q25 (Cash.Proof.normNeg _ _ _ q28 q33) q33
                          have q35 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q34 q4
                          have q38 := fun (q36 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q3 q2 _ _ _ q28 (@Cash.Proof.normNeg _ _ q2 _ _ q25 q33) q33) q36
                          have q40 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                          have q41 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q40
                          have q43 := fun (q39 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q42 := (Cash.Proof.hadd _ _ _ _ _ q39 q41 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :);
                            (Cash.Proof.hfalse q42 :)
                          have q46 := fun (q1 : ¬q3 = q2) => have q44 := (Or.resolve_left (Or.imp q35 q38 (Cash.Proof.neCases _ _ _ q1)) q43 :); have q45 := (Cash.Proof.hadd _ _ _ _ _ q44 (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl
                            (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q45 :)
                          exact Classical.byContradiction q46)
  · rw [max_eq_left h]; (set_option backward.isDefEq.respectTransparency false in
                         let q2 := (x - x) ^ 2 + (y - x) ^ 2
                         let q3 := (x - y) ^ 2
                         have q5 := @Scale.instIsStrictOrderedRingR g
                         let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                         let q7 := Cash.Proof.pre y 1 Cash.Proof.eps
                         have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 y) q8
                         have q10 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 x) q9 q10
                         have q12 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                         have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                         have q14 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q7)
                         have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                         have q16 := Cash.Proof.mulR _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj _ _ _ _)
                         have q17 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q7)
                         have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                         have q19 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                         have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                         have q21 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs _ _ _ _)
                         have q22 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 2 Cash.Proof.eps))
                         have q23 := @Cash.Proof.aLeaf (Scale.R g) q6 (Cash.Proof.pre x 1 q7) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.aj _ _ _ _)
                         have q25 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ q6 _ _ q11) (Cash.Proof.mulL _ _ _ _ _ _ q16 q21 q24)
                         have q26 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 x) q26
                         have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 x) q27 q26
                         have q29 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q28) (@Cash.Proof.mzl (Scale.R g) q6 Cash.Proof.z)
                         have q30 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normSub _ _ y x _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 y) q27 (@Cash.Proof.aj _ _ _ _))) (@Cash.Proof.mulL _ _ _ _ _ _ _ _
                           (@Cash.Proof.mulR _ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf _ _ q7 q7 _ _ _ _ q12 rfl) (@Cash.Proof.mLeaf _ _ q7 _ _ _ _ _ q14 rfl) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ _ _
                           (@Cash.Proof.mLeaf _ _ _ q7 _ _ _ _ q17 rfl) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ q19 rfl) (@Cash.Proof.ajs _ _ _ _)) q24)
                         have q31 := Cash.Proof.normAdd _ _ _ _ _ q29 q30 (@Cash.Proof.azl _ _ _)
                         have q32 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q33 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre x 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                         have q35 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre x 1 q7) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                         have q37 := Cash.Proof.normSub _ _ _ _ _ q25 (Cash.Proof.normNeg _ _ _ q31 q36) q36
                         have q38 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q37 q4
                         have q41 := fun (q39 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ _ _ q31 (@Cash.Proof.normNeg _ _ q3 _ _ q25 q36) q36) q39
                         have q43 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                         have q44 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q43
                         have q46 := fun (q42 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q45 := (Cash.Proof.hadd _ _ _ _ _ q42 q44 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q45 :)
                         have q49 := fun (q1 : ¬q2 = q3) => have q47 := (Or.resolve_left (Or.imp q38 q41 (Cash.Proof.neCases _ _ _ q1)) q46 :); have q48 := (Cash.Proof.hadd _ _ _ _ _ q47 (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl
                           (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q48 :)
                         exact Classical.byContradiction q49)

theorem d_sq_meet :
    (X ⊓ Y).d X ^ 2 + (X ⊓ Y).d Y ^ 2 = X.d Y ^ 2 := by
  (suffices q0 : ∀ (x y : Scale.R g), (min x y - x) ^ 2 + (min x y - y) ^ 2 = (x - y) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := Joint.stat_add _ (Joint.stat_d _ (Joint.rep_inf _ q1 q2) q1) (Joint.stat_d _ (Joint.rep_inf _ q1 q2) q2)
      have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
      exact Joint.stat_eq _ q3 (Joint.stat_d _ q1 q2) (@Joint.last _ A V X Y (joint X Y) _ q6)); intro x y)
  rcases le_total x y with h|h
  · rw [min_eq_left h]; (set_option backward.isDefEq.respectTransparency false in
                         let q2 := (x - y) ^ 2
                         let q3 := (x - x) ^ 2 + q2
                         have q5 := @Scale.instIsStrictOrderedRingR g
                         let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                         let q7 := Cash.Proof.pre y 1 Cash.Proof.eps
                         have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 y) q8
                         have q10 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 x) q9 q10
                         have q12 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                         have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                         have q14 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q7)
                         have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                         have q16 := Cash.Proof.mulR _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj _ _ _ _)
                         have q17 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q7)
                         have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                         have q19 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                         have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                         have q21 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs _ _ _ _)
                         have q22 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 2 Cash.Proof.eps))
                         have q23 := @Cash.Proof.aLeaf (Scale.R g) q6 (Cash.Proof.pre x 1 q7) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.aj _ _ _ _)
                         have q25 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ q6 _ _ q11) (Cash.Proof.mulL _ _ _ _ _ _ q16 q21 q24)
                         have q26 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 x) q26
                         have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 x) q27 q26
                         have q29 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q28) (@Cash.Proof.mzl (Scale.R g) q6 Cash.Proof.z)
                         have q30 := Cash.Proof.normAdd _ _ _ _ _ q29 q25 (@Cash.Proof.azl _ _ _)
                         have q31 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q32 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre x 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                         have q34 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre x 1 q7) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                         have q36 := Cash.Proof.normSub _ _ _ _ _ q25 (Cash.Proof.normNeg _ _ _ q30 q35) q35
                         have q37 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q36 q4
                         have q40 := fun (q38 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q3 q2 _ _ _ q30 (@Cash.Proof.normNeg _ _ q2 _ _ q25 q35) q35) q38
                         have q42 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                         have q43 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q42
                         have q45 := fun (q41 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q44 := (Cash.Proof.hadd _ _ _ _ _ q41 q43 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q44 :)
                         have q48 := fun (q1 : ¬q3 = q2) => have q46 := (Or.resolve_left (Or.imp q37 q40 (Cash.Proof.neCases _ _ _ q1)) q45 :); have q47 := (Cash.Proof.hadd _ _ _ _ _ q46 (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl
                           (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q47 :)
                         exact Classical.byContradiction q48)
  · rw [min_eq_right h]; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := (y - x) ^ 2 + (y - y) ^ 2
                          let q3 := (x - y) ^ 2
                          have q5 := @Scale.instIsStrictOrderedRingR g
                          let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                          have q7 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 y) q7
                          let q9 := Cash.Proof.pre x 1 Cash.Proof.eps
                          have q10 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                          have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 x) q8 q10
                          have q12 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                          have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                          have q14 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q9)
                          have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                          have q16 := Cash.Proof.mulR _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj _ _ _ _)
                          have q17 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q9)
                          have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                          have q19 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                          have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                          have q21 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs _ _ _ _)
                          have q22 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 2 Cash.Proof.eps))
                          have q23 := @Cash.Proof.aLeaf (Scale.R g) q6 (Cash.Proof.pre y 1 q9) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.aj _ _ _ _)
                          have q25 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ q6 _ _ q11) (Cash.Proof.mulL _ _ _ _ _ _ q16 q21 q24)
                          have q26 := @Cash.Proof.cLeaf (Scale.R g) q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 x) q26
                          have q28 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                          have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 y) q27 q28
                          have q30 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q29) (@Cash.Proof.mulL _ _ _ _ _ _ _ _ (@Cash.Proof.mulR _ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf _ _ q9 q9 _ _ _ _ q12 rfl)
                            (@Cash.Proof.mLeaf _ _ q9 _ _ _ _ _ q14 rfl) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf _ _ _ q9 _ _ _ _ q17 rfl) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ q19 rfl)
                            (@Cash.Proof.ajs _ _ _ _)) q24)
                          have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 y) q8 q7
                          have q32 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q31) (@Cash.Proof.mzl (Scale.R g) q6 Cash.Proof.z)
                          have q33 := Cash.Proof.normAdd _ _ _ _ _ q30 q32 (@Cash.Proof.azr _ _ _)
                          have q34 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre x 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q35 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre y 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                          have q37 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre y 1 q9) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                          have q39 := Cash.Proof.normSub _ _ _ _ _ q25 (Cash.Proof.normNeg _ _ _ q33 q38) q38
                          have q40 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q39 q4
                          have q43 := fun (q41 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ _ _ q33 (@Cash.Proof.normNeg _ _ q3 _ _ q25 q38) q38) q41
                          have q45 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                          have q46 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q45
                          have q48 := fun (q44 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q47 := (Cash.Proof.hadd _ _ _ _ _ q44 q46 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :);
                            (Cash.Proof.hfalse q47 :)
                          have q51 := fun (q1 : ¬q2 = q3) => have q49 := (Or.resolve_left (Or.imp q40 q43 (Cash.Proof.neCases _ _ _ q1)) q48 :); have q50 := (Cash.Proof.hadd _ _ _ _ _ q49 (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl
                            (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q50 :)
                          exact Classical.byContradiction q51)

theorem d_sq_chain (h : X ≤ Y) (k : Y ≤ Z) :
    X.d Y ^ 2 + Y.d Z ^ 2 ≤ X.d Z ^ 2 := by
  have d := X.d_sort Y Z Y
  simpa [h,k] using d

end Pt

variable {B C : Arena g} {W : B.Obj} {U : C.Obj}

/-- Isometric order-preserving, carrying constants to constants.
Implies compatibility with all the Arena operations and metrics.
No legality assumed here. -/
structure Embeds (f : V.Pt → W.Pt) : Prop where
  d (X Y) : (f X).d (f Y) = X.d Y
  mono : Monotone f
  const (a) : f (V.const a) = W.const a

namespace Embeds
variable {f : V.Pt → W.Pt} (h : Embeds f) (X Y : V.Pt)
include h

theorem zero : f 0 = 0 := h.const 0

theorem norm : (f X).norm = X.norm := by simpa [h.zero] using h.d X 0

theorem pair : (f X).pair (f Y) = X.pair Y := by
  have z := (f X).d_sq (f Y)
  rw [h.d,h.norm,h.norm] at z
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Pt.pair (f X) (f Y)
   have q4 := @Scale.instIsStrictOrderedRingR g
   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   have q6 := @Cash.Proof.normAtom (Scale.R g) q5 (Pt.pair X Y)
   let q7 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) q8
   let q10 := Cash.Proof.pre (Pt.pair X Y) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q12 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q11
   have q14 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (Pt.pair X Y)) => @Cash.Proof.certify _ q5 _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q9 q12) q3
   have q16 := @Cash.Proof.cLeaf (Scale.R g) q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) (Cash.Proof.normNeg _ _ _ q6 q16) (@Cash.Proof.ajs _ _ _ _)
   have q18 := fun (q15 : Cash.Proof.cmp Cash.Proof.Kind.gt (Pt.pair X Y) q2) => Cash.Proof.certify _ _ _ _ q17 q15
   have q20 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (Pt.norm X))
   have q21 := Cash.Proof.preB (Pt.norm X) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q23 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (Pt.norm Y))
   have q24 := Cash.Proof.preB (Pt.norm Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   let q26 := Cash.Proof.pre (Pt.norm X) 2 Cash.Proof.eps
   let q27 := Cash.Proof.pre (Pt.norm Y) 2 Cash.Proof.eps
   have q28 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
   have q29 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q20 q22) (Cash.Proof.powDouble _ _ _ _ q23 q25) q28
   have q30 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ _ q2 _ _ _ (@Cash.Proof.normNat _ _ 2) (@Cash.Proof.normAtom (Scale.R g) q5 q2) (@Cash.Proof.mLeaf _ _ _ q7 q7 _ _ _ (@Cash.Proof.epsL _ _ q7) rfl)) q30
   have q32 := Cash.Proof.normSub _ _ _ _ _ q29 q31 (@Cash.Proof.aj _ _ _ _)
   have q33 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (Pt.d X Y))
   have q34 := Cash.Proof.preB (Pt.d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   let q36 := Cash.Proof.pre (Pt.d X Y) 2 Cash.Proof.eps
   have q37 := @Cash.Proof.cLeaf (Scale.R g) q5 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q33 q35) q37
   have q39 := Cash.Proof.normSub _ _ _ _ _ q32 q38 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q40 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 z
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q36) rfl
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q26) rfl
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q27) rfl
   have q44 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   let q46 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
   have q47 := Cash.Proof.mulL _ _ _ _ _ _ q41 (Cash.Proof.mulL _ _ _ _ _ _ q42 q43 q44) (@Cash.Proof.aj (Scale.R g) q5 q45 q46)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q7) rfl
   have q49 := Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@Cash.Proof.aj _ _ _ _)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q10) rfl
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q7) rfl
   have q52 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj _ _ _ _)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q5 q10) rfl
   have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q5 2) q6 q54
   have q56 := @Cash.Proof.cLeaf (Scale.R g) q5 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q57 := Cash.Proof.normSub _ _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q55 q56) (@Cash.Proof.ajs _ _ _ _)
   have q58 := Cash.Proof.normSub _ _ _ _ _ q57 q38 (@Cash.Proof.ajs _ _ _ _)
   have q59 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q58 (@Pt.d_sq g A V X Y)
   let q60 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
   have q61 := Cash.Proof.right0 _ _ _ _ _ q56 (@Cash.Proof.azl (Scale.R g) q5 q60)
   have q62 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q60
   let q63 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q60
   let q64 := Cash.Proof.leaf ⟨0, 2, 0⟩ q7
   have q65 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q61 q62) (@Cash.Proof.aj (Scale.R g) q5 q63 q64)
   have q67 := @Cash.Proof.cLeaf (Scale.R g) q5 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q68 := @Cash.Proof.cLeaf (Scale.R g) q5 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q37 q69 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   let q71 := Cash.Proof.node q45 q46
   let q72 := Cash.Proof.leaf ⟨2, 0, 0⟩ q7
   have q73 := @Cash.Proof.both (Scale.R g) _ q71 q72 q63 q64 Cash.Proof.z Cash.Proof.z Cash.Proof.z q70 q30 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q75 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q11)) => have q53 := (Cash.Proof.hmul _ _ _ _ _ q19 (@Cash.Proof.hpos (Scale.R g) q5 (⟨2, 0, 0⟩) rfl) q52 :);
     have q66 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q53 q59 q65 :); have q74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q40 q49) q66 q73 :); (Cash.Proof.hfalse q74 :)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q10) rfl
   let q78 := Cash.Proof.leaf ⟨2, 0, 0⟩ q10
   have q79 := Cash.Proof.mulL _ _ _ _ _ _ q77 (Cash.Proof.mulL _ _ _ _ _ _ q42 q43 q44) (@Cash.Proof.aj (Scale.R g) q5 q78 q46)
   let q80 := Cash.Proof.node q78 q46
   have q81 := Cash.Proof.mulL _ _ _ _ _ _ q41 q79 (@Cash.Proof.aj (Scale.R g) q5 q45 q80)
   have q82 := @Cash.Proof.cLeaf (Scale.R g) q5 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q83 := @Cash.Proof.right0 (Scale.R g) _ q78 q46 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10) Cash.Proof.z q46 q82 (@Cash.Proof.azl (Scale.R g) q5 q46)
   have q84 := @Cash.Proof.right1 (Scale.R g) _ q45 q80 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10) q46 q71 q83 (@Cash.Proof.aj (Scale.R g) q5 q45 q46)
   have q85 := @Cash.Proof.left0 (Scale.R g) _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q10) q72 (Cash.Proof.node q45 q80) q71 (Cash.Proof.node q71 q72) q84 (@Cash.Proof.aj (Scale.R g) q5 q71 q72)
   have q87 := @Cash.Proof.cLeaf (Scale.R g) q5 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.cLeaf (Scale.R g) q5 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := @Cash.Proof.cLeaf (Scale.R g) q5 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q91 := Cash.Proof.both _ _ _ _ _ _ _ q87 q90 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q92 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q93 := @Cash.Proof.both (Scale.R g) _ q63 q64 q71 q72 Cash.Proof.z Cash.Proof.z Cash.Proof.z q91 q92 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q95 := fun (q76 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7))) => have q86 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hmul _ _ _ _ _ _ _ q76
     (@Cash.Proof.hpos (Scale.R g) q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mulL _ _ _ _ _ _ q72 _ (@Cash.Proof.mLeaf _ _ q10 _ q10 _ _ _ (@Cash.Proof.epsR (Scale.R g) q5 q10) rfl) (@Cash.Proof.mLeaf _ _ q7 _ q7 _ _ _ (@Cash.Proof.epsR
     (Scale.R g) q5 q7) rfl) (@Cash.Proof.aj _ _ _ q72))) (Cash.Proof.heqMul _ _ _ q59 q81) q85 :); have q94 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q86 q93 :); (Cash.Proof.hfalse q94 :)
   have q97 := fun (q1 : ¬q2 = Pt.pair X Y) => Or.elim (Or.imp q14 q18 (Cash.Proof.neCases _ _ _ q1)) q75 q95
   exact Classical.byContradiction q97)

theorem tr : (f X).tr = X.tr := by simpa [h.const] using h.pair X (V.const 1)

theorem mass : W.mass = V.mass := by simpa [h.const] using h.tr (V.const 1)

theorem smul (a : g.R) : f (a • X) = a • f X := by
  have z := (f (a • X)).d_sq (a • f X)
  rw [h.norm,Pt.norm_smul,Pt.norm_smul,h.norm,Pt.pair_smul,h.pair,Pt.smul_pair,Pt.pair_self] at z
  rw [← Pt.d_eq_zero]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Pt.d (f (a • X)) (a • f X)
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre (Pt.norm X) 1 Cash.Proof.eps)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max a 0) _ _ _ 1 q5) rfl
   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (max a 0)) (@Cash.Proof.normAtom (Scale.R g) q4 (Pt.norm X)) q6
   have q8 := Cash.Proof.preB (Pt.norm X) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (max a 0) _ _ _ 1 1 q8) rfl
   have q10 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q7) q9
   have q11 := @Cash.Proof.aLeaf (Scale.R g) q4 (Cash.Proof.pre (max a 0) 2 (Cash.Proof.pre (Pt.norm X) 2 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q12 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (Pt.norm X))
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
   have q14 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre (Pt.norm X) 2 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max a 0) _ _ _ 1 q14) rfl
   have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (max a 0)) (Cash.Proof.powDouble _ _ _ _ q12 q13) q15
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (max a 0) _ _ _ 1 1 q14) rfl
   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (max a 0)) q16 q17
   have q19 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre (max a 0) 2 (Cash.Proof.pre (Pt.norm X) 2 Cash.Proof.eps))
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q19 (@Eq.refl Bool true)
   have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) q18 q20
   have q22 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (max a 0) 2 (Cash.Proof.pre (Pt.norm X) 2 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q23 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q10 q10 q11) (Cash.Proof.normNeg _ _ _ q21 q22) q22
   have q24 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2)
   have q25 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   have q27 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre q2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q24 q26) q27
   have q29 := Cash.Proof.normSub _ _ _ _ _ q23 q28 (@Cash.Proof.azl _ _ _)
   have q30 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 z
   have q32 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) q32
   have q34 := @Cash.Proof.azl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) q33 q34
   have q36 := fun (q31 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 0) => Cash.Proof.certify _ _ _ _ q35 q31
   have q39 := fun (q37 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
     (Scale.R g) q4) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q37
   have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.azr _ _ _)) (@Pt.d_nonneg g B W (f (a • X)) (a • f X))
   have q43 := fun (q40 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) => have q42 := (Cash.Proof.hadd _ _ _ _ _ q40 q41 (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) :);
     (Cash.Proof.hfalse q42 :)
   have q46 := fun (q1 : ¬q2 = 0) => have q44 := (Or.resolve_left (Or.imp q36 q39 (Cash.Proof.neCases _ _ _ q1)) q43 :); have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.hmul _ _ _ _ _ q44 q44 q26)
     (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q45 :)
   exact Classical.byContradiction q46)

theorem add : f (X+Y) = f X + f Y := by
  have z := (f (X+Y)).d_sq (f X + f Y)
  rw [h.norm,Pt.norm_add_sq, Pt.norm_add_sq,h.norm,h.norm,h.pair] at z
  have b := Pt.pair_superadd_right (f (X+Y)) (f X) (f Y)
  rw [h.pair,h.pair] at b
  have a : (X+Y).pair X + (X+Y).pair Y =
      X.norm ^ 2 + Y.norm ^ 2 + 2 * X.pair Y := by (suffices q0 : ∀ (x y : Scale.R g), (x + y) * x + (x + y) * y = x ^ 2 + y ^ 2 + 2 * (x * y) from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) Pt.pair X Y (Pt.joint X Y)
                                                       have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) Pt.pair X Y (Pt.joint X Y)
                                                       have q3 := Joint.stat_add _ (Joint.stat_pair _ (Joint.rep_add _ q1 q2) q1) (Joint.stat_pair _ (Joint.rep_add _ q1 q2) q2)
                                                       have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
                                                       exact Joint.stat_eq _ q3 (@Joint.stat_add g _ _ _ _ _ _ _ X Y _ _ _ _ _ (@Joint.stat_add g _ _ _ _ _ _ _ X Y _ _ _ _ _ (@Joint.stat_norm g A V X Y _ X _ q1)
                                                         (@Joint.stat_norm g A V X Y _ Y _ q2)) (@Joint.stat_mul g _ _ _ _ _ _ _ X Y _ _ _ _ (@Joint.stat_pair g _ _ _ _ _ _ _ X Y _ X _ Y _ q1 q2))) (@Joint.last _ A V X Y
                                                         (Pt.joint X Y) _ q6)); intro _ _); 
                                                             (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 qi2
                                                              let q2 := (qi1 + qi2) * qi1 + (qi1 + qi2) * qi2
                                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q4 := qi1 ^ 2 + qi2 ^ 2 + 2 * (qi1 * qi2)
                                                              have q6 := @Scale.instIsStrictOrderedRingR g
                                                              let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
                                                              have q8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1)
                                                              have q9 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
                                                              have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                                              have q11 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi2)
                                                              have q12 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
                                                              have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                                              have q14 := @Cash.Proof.ajs (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps))
                                                              have q15 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q8 q10) (Cash.Proof.powDouble _ _ _ _ q11 q13) q14
                                                              have q16 := @Cash.Proof.epsL (Scale.R g) q7 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                              have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q16) rfl
                                                              have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q17
                                                              let q19 := Cash.Proof.pre qi1 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                              have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q7 q19) rfl
                                                              have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q7 2) q18 q20
                                                              have q22 := Cash.Proof.normAdd _ _ _ _ _ q15 q21 (@Cash.Proof.aj _ _ _ _)
                                                              have q23 := @Cash.Proof.epsR (Scale.R g) q7 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                              have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q23) rfl
                                                              have q25 := Cash.Proof.mulL _ _ _ _ _ _ q24 q10 (@Cash.Proof.ajs _ _ _ _)
                                                              have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (@Cash.Proof.normAtom (Scale.R g) q7 qi2)
                                                                (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q7 qi1) q25
                                                              have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (@Cash.Proof.normAtom (Scale.R g) q7 qi2)
                                                                (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q7 qi2) (@Cash.Proof.mulL _ _ _ _ _ _ _ _ q13 q17 (@Cash.Proof.aj _ _ _ _))
                                                              have q28 := @Cash.Proof.aLeaf (Scale.R g) q7 q19 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                              have q29 := Cash.Proof.both _ _ _ _ _ _ _ q14 q28 (@Cash.Proof.aj _ _ _ _)
                                                              have q30 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q31 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                              have q33 := @Cash.Proof.cLeaf (Scale.R g) q7 q19 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                              have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                              have q35 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q26 q27 q29) q34
                                                              have q37 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q22 q35 q34) q5
                                                              have q40 := fun (q38 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q4 _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q26 q27 q29)
                                                                (@Cash.Proof.normNeg _ _ q4 _ _ q22 q34) q34) q38
                                                              have q42 := @Cash.Proof.mzl (Scale.R g) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                              have q43 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q7) q42
                                                              have q45 := fun (q41 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q44 := (Cash.Proof.hadd _ _ _ _ _ q41 q43 (@Cash.Proof.azl
                                                                (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q44 :)
                                                              have q48 := fun (q1 : ¬q2 = q4) => have q46 := (Or.resolve_left (Or.imp q37 q40 (Cash.Proof.neCases _ _ _ q1)) q45 :); have q47 := (Cash.Proof.hadd _ _ _ _ _ q46 (@Cash.Proof.hz
                                                                (Scale.R g) q7) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q47 :)
                                                              exact Classical.byContradiction q48)
  rw [← Pt.d_eq_zero]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := X + Y
   let q3 := f X + f Y
   let q4 := Pt.d (f q2) q3
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   have q7 := @Cash.Proof.normAtom (Scale.R g) q6 (Pt.pair (f q2) q3)
   have q8 := @Cash.Proof.normAtom (Scale.R g) q6 (Pt.pair q2 X)
   have q9 := @Cash.Proof.normAtom (Scale.R g) q6 (Pt.pair q2 Y)
   have q10 := Cash.Proof.normAdd _ _ _ _ _ q8 q9 (@Cash.Proof.ajs _ _ _ _)
   let q11 := Cash.Proof.pre (Pt.pair q2 Y) 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf (Scale.R g) q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q13 := Cash.Proof.pre (Pt.pair q2 X) 1 Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf (Scale.R g) q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.both _ _ _ _ _ _ _ q12 q14 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q16 := Cash.Proof.pre (Pt.pair (f q2) q3) 1 Cash.Proof.eps
   have q17 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13))
   have q18 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q10 q15) q17
   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 b
   have q20 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (Pt.norm X))
   have q21 := Cash.Proof.preB (Pt.norm X) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q23 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (Pt.norm Y))
   have q24 := Cash.Proof.preB (Pt.norm Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   let q26 := Cash.Proof.pre (Pt.norm X) 2 Cash.Proof.eps
   let q27 := Cash.Proof.pre (Pt.norm Y) 2 Cash.Proof.eps
   have q28 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
   have q29 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q20 q22) (Cash.Proof.powDouble _ _ _ _ q23 q25) q28
   have q30 := @Cash.Proof.normAtom (Scale.R g) q6 (Pt.pair X Y)
   let q31 := Cash.Proof.pre (Pt.pair X Y) 1 Cash.Proof.eps
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q31) rfl
   have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) q30 q32
   have q34 := Cash.Proof.normAdd _ _ _ _ _ q29 q33 (@Cash.Proof.ajs _ _ _ _)
   have q35 := Cash.Proof.normSub _ _ _ _ _ q34 (Cash.Proof.normNeg _ _ _ q10 q15) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have q36 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q35 a
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q11) rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q31) rfl
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q13) rfl
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q26) rfl
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q27) rfl
   have q42 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q44 := @Cash.Proof.aj (Scale.R g) q6 q43 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27))
   have q45 := Cash.Proof.mulL _ _ _ _ _ _ q39 (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42) q44
   have q46 := Cash.Proof.mulL _ _ _ _ _ _ q38 q45 (@Cash.Proof.aj _ _ _ _)
   have q47 := Cash.Proof.mulL _ _ _ _ _ _ q37 q46 (@Cash.Proof.aj _ _ _ _)
   have q48 := @Cash.Proof.aLeaf (Scale.R g) q6 q31 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   have q49 := @Cash.Proof.aLeaf (Scale.R g) q6 q26 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q50 := @Cash.Proof.aLeaf (Scale.R g) q6 q27 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q51 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q26) (Cash.Proof.leaf ⟨2, 0, 0⟩ q27)
   have q52 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨4, 0, 0⟩ q31) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q26) (Cash.Proof.leaf ⟨2, 0, 0⟩ q27))
   have q53 := Cash.Proof.both _ _ _ _ _ _ _ q48 (Cash.Proof.both _ _ _ _ _ _ _ q49 q50 q51) q52
   have q54 := @Cash.Proof.cLeaf (Scale.R g) q6 q16 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q16) (@Eq.refl Bool true)
   have q56 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q57 := @Cash.Proof.normMul (Scale.R g) _ 2 (Pt.pair (f q2) q3) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨2, 0, 0⟩ q16) (@Cash.Proof.normNat (Scale.R g) q6 2) q7 q55
   have q58 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q34 q34 q53) (Cash.Proof.normNeg _ _ _ q57 q54) (@Cash.Proof.aj _ _ _ _)
   have q59 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4)
   have q60 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   let q62 := Cash.Proof.pre q4 2 Cash.Proof.eps
   have q63 := @Cash.Proof.cLeaf (Scale.R g) q6 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q59 q61) q63
   have q65 := Cash.Proof.normSub _ _ _ _ _ q58 q64 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have q66 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q65 z
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q31) rfl
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q62) (@Eq.refl Bool true)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q26) rfl
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q27) rfl
   let q71 := Cash.Proof.leaf ⟨0, 1, 1⟩ q62
   let q72 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
   have q73 := Cash.Proof.mulL _ _ _ _ _ _ q68 (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q28) (@Cash.Proof.aj (Scale.R g) q6 q71 q72)
   let q74 := Cash.Proof.leaf ⟨2, 0, 0⟩ q31
   let q75 := Cash.Proof.node q71 q72
   have q76 := Cash.Proof.mulL _ _ _ _ _ _ q67 q73 (@Cash.Proof.aj (Scale.R g) q6 q74 q75)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q16) (@Eq.refl Bool true)
   let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q79 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q74 q75) q78
   have q80 := Cash.Proof.heqMul _ _ _ q66 (Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q79)
   let q82 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q83 := @Cash.Proof.cLeaf (Scale.R g) q6 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) q83
   let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q82
   have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q6) q84 (@Cash.Proof.azl (Scale.R g) q6 q85)
   have q87 := fun (q81 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 0) => Cash.Proof.certify _ _ _ _ q86 q81
   have q90 := fun (q88 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
     (Scale.R g) q6) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q88
   have q92 := @Cash.Proof.cLeaf (Scale.R g) q6 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q6) (@Cash.Proof.azl
     (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (@Pt.d_nonneg g B W (f q2) q3)
   have q95 := fun (q91 : Cash.Proof.Holds Cash.Proof.Kind.gt q85) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q91 q93 q92)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q62) rfl
   have q99 := @Cash.Proof.cLeaf (Scale.R g) q6 q62 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q100 := @Cash.Proof.left0 (Scale.R g) _ q71 q72 (Cash.Proof.leaf ⟨1, 0, 1⟩ q62) Cash.Proof.z q72 q99 (@Cash.Proof.azl (Scale.R g) q6 q72)
   have q101 := Cash.Proof.left1 _ _ _ _ _ q100 (@Cash.Proof.aj (Scale.R g) q6 q74 q72)
   have q102 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q74 q72) q78
   have q104 := @Cash.Proof.cLeaf (Scale.R g) q6 q31 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q105 := @Cash.Proof.cLeaf (Scale.R g) q6 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q106 := @Cash.Proof.cLeaf (Scale.R g) q6 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := Cash.Proof.both _ _ _ _ _ _ _ q105 q106 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q108 := @Cash.Proof.left1 (Scale.R g) _ q43 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)) q72 Cash.Proof.z q43 q107 (@Cash.Proof.azr (Scale.R g) q6 q43)
   have q109 := Cash.Proof.both _ _ _ _ _ _ _ q104 q108 (@Cash.Proof.azl (Scale.R g) q6 q43)
   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q111 := Cash.Proof.left1 _ _ _ _ _ q109 (@Cash.Proof.aj (Scale.R g) q6 q110 q43)
   have q112 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q110 q43) q78
   have q115 := fun (q1 : ¬q4 = 0) => have q96 := (Or.resolve_left (Or.imp q87 q90 (Cash.Proof.neCases _ _ _ q1)) q95 :); have q98 := (@Cash.Proof.hmul (Scale.R g) _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q62)
     (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q62) (Cash.Proof.hmul _ _ _ _ _ q96 q96 q61) (@Cash.Proof.hpos (Scale.R g) q6 (⟨1, 0, 1⟩) rfl) q97 :);
     have q103 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q80 q98 (Cash.Proof.left0 _ _ _ _ _ q101 q102) :); have q113 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q36 q47) q103
     (Cash.Proof.right0 _ _ _ _ _ q111 q112) :); have q114 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q113 (@Cash.Proof.both _ _ _ _ _ q78 _ _ _ (@Cash.Proof.both _ _ _ _ q110 q43 _ _ _ (@Cash.Proof.cLeaf _ _ q11 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q13 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q114 :)
   exact Classical.byContradiction q115)

theorem shift (a : g.R) : f (X.shift a) = (f X).shift a := by
  unfold Pt.shift; rw [h.add,h.const]

theorem seg (t : g.R) : f (X.seg Y t) = (f X).seg (f Y) t := by
  unfold Pt.seg; rw [h.add,h.smul,h.smul]

theorem injective : Function.Injective f := by
  intro x y e
  rw [← Pt.d_eq_zero,← h.d,e,Pt.d_self]

theorem sup : f (X ⊔ Y) = f X ⊔ f Y := by
  have b : f X ⊔ f Y ≤ f (X ⊔ Y) := sup_le (h.mono le_sup_left) (h.mono le_sup_right)
  have u := Pt.d_sq_chain (f X) _ _ le_sup_left b
  have v := Pt.d_sq_chain (f Y) _ _ le_sup_right b
  have a := Pt.d_sq_join (f X) (f Y)
  rw [h.d] at u v a
  symm; rw [← Pt.d_eq_zero]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := f X ⊔ f Y
   let q3 := X ⊔ Y
   let q4 := Pt.d q2 (f q3)
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   have q7 := Cash.Proof.preB (Pt.d X q3) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
   have q9 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q8
   have q10 := Cash.Proof.preB (Pt.d (f X) q2) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q12 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q11
   have q13 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4)
   have q14 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
   let q16 := Cash.Proof.pre (Pt.d (f X) q2) 2 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   let q18 := Cash.Proof.pre q4 2 Cash.Proof.eps
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   have q20 := Cash.Proof.normAdd _ _ _ _ _ q12 (Cash.Proof.powDouble _ _ _ _ q13 q15) (@Cash.Proof.ajs (Scale.R g) q6 q17 q19)
   have q21 := @Cash.Proof.cLeaf (Scale.R g) q6 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf (Scale.R g) q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q24 := @Cash.Proof.both (Scale.R g) _ q19 q17 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) Cash.Proof.z Cash.Proof.z Cash.Proof.z q21 q22 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q25 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q20 q24) (@Cash.Proof.aj _ _ _ _)
   have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 u
   have q27 := Cash.Proof.preB (Pt.d (f Y) q2) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q29 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q28
   let q30 := Cash.Proof.pre (Pt.d (f Y) q2) 2 Cash.Proof.eps
   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   have q32 := Cash.Proof.normAdd _ _ _ _ _ q29 (Cash.Proof.powDouble _ _ _ _ q13 q15) (@Cash.Proof.aj (Scale.R g) q6 q31 q19)
   have q33 := @Cash.Proof.cLeaf (Scale.R g) q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q33 q21 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q35 := Cash.Proof.preB (Pt.d Y q3) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   have q37 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q36
   let q38 := Cash.Proof.pre (Pt.d Y q3) 2 Cash.Proof.eps
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
   have q41 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q39 q40) q23
   have q42 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q39 q40) q41
   have q43 := Cash.Proof.normSub _ _ _ _ _ q37 (Cash.Proof.normNeg _ _ _ q32 q34) q42
   have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 v
   let q46 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q47 := @Cash.Proof.cLeaf (Scale.R g) q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) q47
   let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q6) q48 (@Cash.Proof.azl (Scale.R g) q6 q49)
   have q51 := fun (q45 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 0) => Cash.Proof.certify _ _ _ _ q50 q45
   have q54 := fun (q52 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
     (Scale.R g) q6) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q52
   have q56 := @Cash.Proof.cLeaf (Scale.R g) q6 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q6) (@Cash.Proof.azl
     (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (@Pt.d_nonneg g B W q2 (f q3))
   have q59 := fun (q55 : Cash.Proof.Holds Cash.Proof.Kind.gt q49) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q55 q57 q56)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q18) (@Eq.refl Bool true)
   let q62 := Cash.Proof.leaf ⟨2, 0, 0⟩ q18
   have q64 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (Pt.d X Y))
   have q65 := Cash.Proof.preB (Pt.d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
   have q67 := Cash.Proof.normAdd _ _ _ _ _ q9 q37 (@Cash.Proof.ajs _ _ _ q39)
   have q68 := @Cash.Proof.cLeaf (Scale.R g) q6 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (Pt.d X q3) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q71 := Cash.Proof.pre (Pt.d X Y) 2 Cash.Proof.eps
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Pt.d X q3) 2 Cash.Proof.eps)
   have q74 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (Cash.Proof.node q72 q73)
   have q75 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q64 q66) (Cash.Proof.normNeg _ _ _ q67 q70) q74
   have q76 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q75 (@Pt.d_sq_join g A V X Y)
   have q77 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q64 q66) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ q17 q31 _ q12 q29 (@Cash.Proof.ajs _ _ q17 q31))
     (@Cash.Proof.both _ _ q31 q17 q40 _ _ _ _ q33 q22 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z))) (@Cash.Proof.right1 _ _ q40 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q40 _))
   have q78 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q77 a
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q30) rfl
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q71) rfl
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q16) rfl
   have q82 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q71) q17
   have q83 := @Cash.Proof.aj (Scale.R g) q6 q31 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q71) q17)
   have q84 := Cash.Proof.mulL _ _ _ _ _ _ q79 (Cash.Proof.mulL _ _ _ _ _ _ q80 q81 q82) q83
   have q85 := Cash.Proof.hadd _ _ _ _ _ q76 (Cash.Proof.heqMul _ _ _ q78 q84) (@Cash.Proof.both _ _ _ _ q31 _ _ q17 _ (@Cash.Proof.left1 _ _ q72 q73 q31 _ _ (@Cash.Proof.ajs _ _ q73 q31) (@Cash.Proof.aj _ _ q72 _))
     (@Cash.Proof.right0 _ _ _ q17 _ _ q17 (@Cash.Proof.cLeaf _ _ q71 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ q17)) (@Cash.Proof.aj _ _ _ q17))
   have q87 := @Cash.Proof.cLeaf (Scale.R g) q6 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.right0 (Scale.R g) _ q31 q73 q40 Cash.Proof.z q73 q87 (@Cash.Proof.azl (Scale.R g) q6 q73)
   have q89 := @Cash.Proof.both (Scale.R g) _ q39 q40 q72 (Cash.Proof.node q31 q73) Cash.Proof.z q73 q73 q68 q88 (@Cash.Proof.azl (Scale.R g) q6 q73)
   have q90 := @Cash.Proof.aLeaf (Scale.R g) q6 q18 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   let q91 := Cash.Proof.node q19 q17
   have q92 := @Cash.Proof.right0 (Scale.R g) _ q62 q17 q23 q19 q91 q90 (@Cash.Proof.aj (Scale.R g) q6 q19 q17)
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q89 q92 (@Cash.Proof.aj (Scale.R g) q6 q73 q91)
   have q96 := fun (q1 : ¬q4 = 0) => have q60 := (Or.resolve_left (Or.imp q51 q54 (Cash.Proof.neCases _ _ _ q1)) q59 :); have q63 := (@Cash.Proof.hmul (Scale.R g) _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q19 (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps) q62 (Cash.Proof.hmul _ _ _ _ _ q60 q60 q15) (@Cash.Proof.hpos (Scale.R g) q6 (⟨2, 0, 0⟩) rfl) q61 :); have q86 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q63 q85
     (@Cash.Proof.right1 _ _ _ q17 q62 _ _ (@Cash.Proof.aj _ _ q62 q17) (@Cash.Proof.aj _ _ _ _)) :); have q94 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q86 q93 :); have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q94
     (@Cash.Proof.both _ _ _ _ q73 q91 _ _ _ q69 (@Cash.Proof.both _ _ q23 _ q19 q17 _ _ _ (@Cash.Proof.cLeaf _ _ q18 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
     (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q95 :)
   exact Classical.byContradiction q96)

theorem inf : f (X ⊓ Y) = f X ⊓ f Y := by
  have b : f (X ⊓ Y) ≤ f X ⊓ f Y := le_inf (h.mono inf_le_left) (h.mono inf_le_right)
  have u := Pt.d_sq_chain _ _ (f X) b inf_le_left
  have v := Pt.d_sq_chain _ _ (f Y) b inf_le_right
  have a := Pt.d_sq_meet (f X) (f Y)
  rw [h.d] at u v a
  rw [← Pt.d_eq_zero]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := X ⊓ Y
   let q3 := f X ⊓ f Y
   let q4 := Pt.d (f q2) q3
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   have q7 := Cash.Proof.preB (Pt.d q2 X) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
   have q9 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q8
   have q10 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4)
   have q11 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   have q13 := Cash.Proof.preB (Pt.d q3 (f X)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   have q15 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q14
   let q16 := Cash.Proof.pre q4 2 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   let q18 := Cash.Proof.pre (Pt.d q3 (f X)) 2 Cash.Proof.eps
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   have q20 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q10 q12) q15 (@Cash.Proof.aj (Scale.R g) q6 q17 q19)
   have q21 := @Cash.Proof.cLeaf (Scale.R g) q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf (Scale.R g) q6 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q24 := @Cash.Proof.both (Scale.R g) _ q17 q19 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) Cash.Proof.z Cash.Proof.z Cash.Proof.z q21 q22 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q25 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q20 q24) (@Cash.Proof.aj _ _ _ _)
   have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 u
   have q27 := Cash.Proof.preB (Pt.d q3 (f Y)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q29 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q28
   let q30 := Cash.Proof.pre (Pt.d q3 (f Y)) 2 Cash.Proof.eps
   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   have q32 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q10 q12) q29 (@Cash.Proof.ajs (Scale.R g) q6 q17 q31)
   have q33 := @Cash.Proof.cLeaf (Scale.R g) q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q33 q21 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q35 := Cash.Proof.preB (Pt.d q2 Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   have q37 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q36
   let q38 := Cash.Proof.pre (Pt.d q2 Y) 2 Cash.Proof.eps
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
   have q41 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q39 q40) q23
   have q42 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q39 q40) q41
   have q43 := Cash.Proof.normSub _ _ _ _ _ q37 (Cash.Proof.normNeg _ _ _ q32 q34) q42
   have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 v
   let q46 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q47 := @Cash.Proof.cLeaf (Scale.R g) q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) q47
   let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q6) q48 (@Cash.Proof.azl (Scale.R g) q6 q49)
   have q51 := fun (q45 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 0) => Cash.Proof.certify _ _ _ _ q50 q45
   have q54 := fun (q52 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
     (Scale.R g) q6) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q52
   have q56 := @Cash.Proof.cLeaf (Scale.R g) q6 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q6) (@Cash.Proof.azl
     (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (@Pt.d_nonneg g B W (f q2) q3)
   have q59 := fun (q55 : Cash.Proof.Holds Cash.Proof.Kind.gt q49) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q55 q57 q56)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q16) (@Eq.refl Bool true)
   let q62 := Cash.Proof.leaf ⟨2, 0, 0⟩ q16
   have q64 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (Pt.d X Y))
   have q65 := Cash.Proof.preB (Pt.d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
   have q67 := Cash.Proof.normAdd _ _ _ _ _ q9 q37 (@Cash.Proof.ajs _ _ _ q39)
   have q68 := @Cash.Proof.cLeaf (Scale.R g) q6 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (Pt.d q2 X) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q71 := Cash.Proof.pre (Pt.d X Y) 2 Cash.Proof.eps
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Pt.d q2 X) 2 Cash.Proof.eps)
   have q74 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (Cash.Proof.node q72 q73)
   have q75 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q64 q66) (Cash.Proof.normNeg _ _ _ q67 q70) q74
   have q76 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q75 (@Pt.d_sq_meet g A V X Y)
   have q77 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q64 q66) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ q19 q31 _ q15 q29 (@Cash.Proof.ajs _ _ q19 q31))
     (@Cash.Proof.both _ _ q31 q19 q40 _ _ _ _ q33 q22 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z))) (@Cash.Proof.right1 _ _ q40 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q40 _))
   have q78 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q77 a
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q30) rfl
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q71) rfl
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q18) rfl
   have q82 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q71) q19
   have q83 := @Cash.Proof.aj (Scale.R g) q6 q31 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q71) q19)
   have q84 := Cash.Proof.mulL _ _ _ _ _ _ q79 (Cash.Proof.mulL _ _ _ _ _ _ q80 q81 q82) q83
   have q85 := Cash.Proof.hadd _ _ _ _ _ q76 (Cash.Proof.heqMul _ _ _ q78 q84) (@Cash.Proof.both _ _ _ _ q31 _ _ q19 _ (@Cash.Proof.left1 _ _ q72 q73 q31 _ _ (@Cash.Proof.ajs _ _ q73 q31) (@Cash.Proof.aj _ _ q72 _))
     (@Cash.Proof.right0 _ _ _ q19 _ _ q19 (@Cash.Proof.cLeaf _ _ q71 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ q19)) (@Cash.Proof.aj _ _ _ q19))
   have q87 := @Cash.Proof.cLeaf (Scale.R g) q6 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.right0 (Scale.R g) _ q31 q73 q40 Cash.Proof.z q73 q87 (@Cash.Proof.azl (Scale.R g) q6 q73)
   have q89 := @Cash.Proof.both (Scale.R g) _ q39 q40 q72 (Cash.Proof.node q31 q73) Cash.Proof.z q73 q73 q68 q88 (@Cash.Proof.azl (Scale.R g) q6 q73)
   have q90 := @Cash.Proof.aLeaf (Scale.R g) q6 q16 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   let q91 := Cash.Proof.node q17 q19
   have q92 := @Cash.Proof.right0 (Scale.R g) _ q62 q19 q23 q17 q91 q90 (@Cash.Proof.aj (Scale.R g) q6 q17 q19)
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q89 q92 (@Cash.Proof.aj (Scale.R g) q6 q73 q91)
   have q96 := fun (q1 : ¬q4 = 0) => have q60 := (Or.resolve_left (Or.imp q51 q54 (Cash.Proof.neCases _ _ _ q1)) q59 :); have q63 := (@Cash.Proof.hmul (Scale.R g) _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q17 (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps) q62 (Cash.Proof.hmul _ _ _ _ _ q60 q60 q12) (@Cash.Proof.hpos (Scale.R g) q6 (⟨2, 0, 0⟩) rfl) q61 :); have q86 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q63 q85
     (@Cash.Proof.right1 _ _ _ q19 q62 _ _ (@Cash.Proof.aj _ _ q62 q19) (@Cash.Proof.aj _ _ _ _)) :); have q94 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q86 q93 :); have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q94
     (@Cash.Proof.both _ _ _ _ q73 q91 _ _ _ q69 (@Cash.Proof.both _ _ q23 _ q17 q19 _ _ _ (@Cash.Proof.cLeaf _ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q18 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
     (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q95 :)
   exact Classical.byContradiction q96)

theorem le_iff : f X ≤ f Y ↔ X ≤ Y := by
  rw [← sup_eq_right,← h.sup,h.injective.eq_iff,sup_eq_right]

theorem clip (a : g.R) : f (X.clip a) = (f X).clip a := by
  unfold Pt.clip; rw [h.inf,h.sup,h.const,h.const]

theorem box (a : g.R) : (f X).box a ↔ X.box a := by
  unfold Pt.box; rw [← h.const,← h.const,h.le_iff,h.le_iff]

theorem owe (a : g.R) : (f X).owe (f Y) a = X.owe Y a := by
  unfold Pt.owe; rw [← h.shift,← h.sup,h.tr,h.tr]

theorem tail (a : g.R) : (f X).tail (f Y) a = X.tail Y a := by
  unfold Pt.tail; rw [← h.shift,← h.sup,h.d]

theorem d₁ : (f X).d₁ (f Y) = X.d₁ Y := by
  unfold Pt.d₁; rw [h.owe,h.owe]

theorem then_embeds {k : W.Pt → U.Pt} (m : Embeds k) : Embeds (fun x => k (f x)) where
  d _ _ := (m.d ..).trans (h.d ..)
  mono := m.mono.comp h.mono
  const a := by rw [h.const,m.const]

theorem inverse {r : W.Pt → V.Pt} (e : ∀ y, f (r y) = y) : Embeds r where
  d x y := by rw [← h.d, e, e]
  mono := fun x y p => (h.le_iff ..).mp (by rwa [e,e])
  const a := h.injective (by rw [e,h.const])

end Embeds

/-! ## Isomorphisms -/

namespace Obj

/-- Arena isomorphism. -/
structure Iso (V : A.Obj) (W : B.Obj) where
  toFun : V.Pt → W.Pt
  invFun : W.Pt → V.Pt
  left_inv (x) : invFun (toFun x) = x
  right_inv (y) : toFun (invFun y) = y
  embeds : Embeds toFun
  legal_to : Legal toFun
  legal_inv : Legal invFun
  rich_to (J : NSA.Obj.{3}) (x : J → V.Pt) : Richly x → Richly (fun j => toFun (x j))
  rich_inv (J : NSA.Obj.{3}) (y : J → W.Pt) : Richly y → Richly (fun j => invFun (y j))

abbrev Aut (V : A.Obj) := V.Iso V

namespace Iso
instance : CoeFun (V.Iso W) (fun _ => V.Pt → W.Pt) := ⟨toFun⟩

def space (A B : Arena g) : Space :=
  let S := Σ V : A.Obj, Σ W : B.Obj, V.Iso W
  ((A.ptSpace.hom B.ptSpace).prod (B.ptSpace.hom A.ptSpace)).prod
    ((gates (fun p : S => p.1) B.ptClub (fun p x => ⟨_,p.2.2 x⟩)).prod
     (gates (fun p : S => p.2.1) A.ptClub (fun p y => ⟨_,p.2.2.invFun y⟩)))

instance : Law (V.Iso W) (space A B) where
  code i := ((Law.code i.toFun,Law.code i.invFun), ⟨_,_,i⟩, ⟨_,_,i⟩)

instance : AllLegal (V.Iso W) :=
  ⟨fun i I => ⟨⟨i.legal_to I,i.legal_inv I⟩,fun J _ _ => i.rich_to J,fun J _ _ => i.rich_inv J⟩⟩

set_option synthInstance.maxSize 1024

/-- Constructor to prove legality with `legal_intro`, `apply Iso.plot`,
`dsimp only` through the two maps of the Iso, then often `rich`. -/
theorem plot {I : Probe} {v : I → A.Obj} {w : I → B.Obj} {t : ∀ i, (v i).Iso (w i)}
    (l : Plot (fun i => (t i).toFun)) (r : Plot (fun i => (t i).invFun))
    (a : ∀ (J : NSA.Obj.{3}) (u : J ⟶ᵢ I) (x : ∀ j, (v (u j)).Pt),
      Richly x → Richly (fun j => t (u j) (x j)))
    (b : ∀ (J : NSA.Obj.{3}) (u : J ⟶ᵢ I) (y : ∀ j, (w (u j)).Pt),
      Richly y → Richly (fun j => (t (u j)).invFun (y j))) : Plot t :=
  ⟨⟨l,r⟩,by rintro J _ ⟨u,rfl⟩; exact a J u,
         by rintro J _ ⟨u,rfl⟩; exact b J u⟩

section
variable {I : NSA.Obj.{3}} {v : I → A.Obj} {w : I → B.Obj} {t : ∀ i, (v i).Iso (w i)}

theorem rich_toFun (hv : Petit v) (hw : Petit w) (ht : Petit t)
    {x : ∀ i, (v i).Pt} (hx : Richly x) : Richly (fun i => t i (x i)) := by
  revert x hx
  (suffices q0 : ∀ (P : Probe) (r : Obj.El (Arr P.obj I)) (u : Obj.El (Arr I P.obj)) {x : (i : Obj.El I) → A.Pt (v (ieval r (ieval u i)))}, Richly x → Richly fun i => (t (ieval r (ieval u i))).toFun (x i) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := OnKernel.all (fun (q1 : Obj.El I) (q2 : Obj.El I) => trivial)
      have q4 := OnKernel.and (Petit.knotted hw) (OnKernel.and (Petit.knotted ht) q3)
      have q5 := OnKernel.factor (OnKernel.and (Petit.knotted hv) q4)
      have q33 := fun (q6 : Probe) (q7 : ∃ (u : Obj.El (Arr q6.obj I)) (r : Obj.El (Arr I q6.obj)), ∀ (i : Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ w (ieval u (ieval r i)) ≍ w i ∧ t (ieval u (ieval r i)) ≍ t i ∧ True) => have q31 := (fun
        (q8 : Obj.El (Arr q6.obj I)) (q9 : ∃ r, ∀ (i : Obj.El I), v (ieval q8 (ieval r i)) ≍ v i ∧ w (ieval q8 (ieval r i)) ≍ w i ∧ t (ieval q8 (ieval r i)) ≍ t i ∧ True) => have q29 := (fun (q10 : Obj.El (Arr I q6.obj))
        (q11 : ∀ (i : Obj.El I), v (ieval q8 (ieval q10 i)) ≍ v i ∧ w (ieval q8 (ieval q10 i)) ≍ w i ∧ t (ieval q8 (ieval q10 i)) ≍ t i ∧ True) => have q21 := (fun (q12 : Obj.El I → B.Obj) (q13 : Obj.El I → B.Obj) (q14 : q12 = q13) =>
        have q19 := (fun (q15 : (i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i))) (q12 i)) (q16 : (i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i))) (q12 i)) (q17 : q15 ≍ q16) => @Eq.ndrec ((i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i)))
        (q12 i)) q15 (fun t' => (∀ {x : (i : Obj.El I) → A.Pt (v (ieval q8 (ieval q10 i)))}, Richly x → Richly fun i => (q15 i).toFun (x i)) ≍ ∀ {x : (i : Obj.El I) → A.Pt (v (ieval q8 (ieval q10 i)))}, Richly x → Richly fun i =>
        (t' i).toFun (x i)) (@HEq.refl Prop _) q16 (@eq_of_heq _ q15 q16 q17) :); (@Eq.ndrec _ _ (fun w' => ∀ (t : (i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i))) (q12 i)) (t' : (i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i)))
        (w' i)), t ≍ t' → (∀ {x : (i : Obj.El I) → A.Pt (v (ieval q8 (ieval q10 i)))}, Richly x → Richly fun i => (t i).toFun (x i)) ≍ ∀ {x : (i : Obj.El I) → A.Pt (v (ieval q8 (ieval q10 i)))}, Richly x → Richly fun i => (t' i).toFun
        (x i)) q19 _ q14 :) :); have q23 := (hoistAux (fun (q22 : Obj.El I) => And.left (q11 q22)) :); have q25 := (fun (q24 : Obj.El I) => And.left (And.right (q11 q24)) :); have q27 := (fun (q26 : Obj.El I) => And.left (And.right
        (And.right (q11 q26))) :); have q28 := (@Eq.ndrec (Obj.El I → A.Obj) (fun i => v (ieval q8 (ieval q10 i))) (fun v' => ∀ (w w' : Obj.El I → B.Obj), w = w' → ∀ (t : (i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i))) (w i))
        (t' : (i : Obj.El I) → Iso (v' i) (w' i)), t ≍ t' → (∀ {x : (i : Obj.El I) → A.Pt (v (ieval q8 (ieval q10 i)))}, Richly x → Richly fun i => (t i).toFun (x i)) ≍ ∀ {x : (i : Obj.El I) → A.Pt (v' i)}, Richly x → Richly fun i =>
        (t' i).toFun (x i)) q21 v (eq_of_heq q23) (fun i => w (ieval q8 (ieval q10 i))) w (eq_of_heq (hoistAux q25)) (fun i => t (ieval q8 (ieval q10 i))) t (hoistAux q27) :); (@Eq.mp _ _ (eq_of_heq q28) (@q0 q6 q8 q10) :) :);
        have q30 := (@Exists.casesOn _ _ (fun x => ∀ {x : (i : Obj.El I) → A.Pt (v i)}, Richly x → Richly fun i => (t i).toFun (x i)) q9 q29 :); (@q30 :) :); have q32 := (@Exists.casesOn _ _ (fun x =>
        ∀ {x : (i : Obj.El I) → A.Pt (v i)}, Richly x → Richly fun i => (t i).toFun (x i)) q7 q31 :); (@q32 :)
      have q34 := @Exists.casesOn _ _ (fun x => ∀ {x : (i : Obj.El I) → A.Pt (v i)}, Richly x → Richly fun i => (t i).toFun (x i)) q5 q33
      exact @q34); intro P r u)
  intro x
  exact (show Plot (fun p => t (r p)) by (set_option backward.isDefEq.respectTransparency false in
                                          have q1 := Plot.app (@legal_ieval_const P.obj I r P) (plot_id P)
                                          exact Plot.app (Petit.legal ht P) q1)).2.1 I u (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) =>
                                                                                                have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                                (GermKit.U.standard (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun
                                                                                                (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage u q10) =>
                                                                                                have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run i))
                                                                                                (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                                (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : Obj.El (Arr I P.obj)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run
                                                                                                (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q32 := (fun (q19 : Obj.El I) (q20 : Reidx q16.stage)
                                                                                                (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _
                                                                                                (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage)
                                                                                                (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                                (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :);
                                                                                                have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ u _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx
                                                                                                (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :);
                                                                                                have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj u q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                ρ.1.2 → ρ.2) (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :);
                                                                                                have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                (@ieval._proof_1 I P.obj q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval u q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i =>
                                                                                                ieval u i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :);
                                                                                                have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g => ∀ (i : Obj.El I), ieval u i = ieval g i)
                                                                                                (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2
                                                                                                (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _
                                                                                                (Arr I P.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q41 :) :);
                                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :)
                                                                                              exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) x

theorem rich_invFun (hv : Petit v) (hw : Petit w) (ht : Petit t)
    {y : ∀ i, (w i).Pt} (hy : Richly y) : Richly (fun i => (t i).invFun (y i)) := by
  revert y hy
  (suffices q0 : ∀ (P : Probe) (r : Obj.El (Arr P.obj I)) (u : Obj.El (Arr I P.obj)) {y : (i : Obj.El I) → B.Pt (w (ieval r (ieval u i)))}, Richly y → Richly fun i => (t (ieval r (ieval u i))).invFun (y i) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := OnKernel.all (fun (q1 : Obj.El I) (q2 : Obj.El I) => trivial)
      have q4 := OnKernel.and (Petit.knotted hw) (OnKernel.and (Petit.knotted ht) q3)
      have q5 := OnKernel.factor (OnKernel.and (Petit.knotted hv) q4)
      have q33 := fun (q6 : Probe) (q7 : ∃ (u : Obj.El (Arr q6.obj I)) (r : Obj.El (Arr I q6.obj)), ∀ (i : Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ w (ieval u (ieval r i)) ≍ w i ∧ t (ieval u (ieval r i)) ≍ t i ∧ True) => have q31 := (fun
        (q8 : Obj.El (Arr q6.obj I)) (q9 : ∃ r, ∀ (i : Obj.El I), v (ieval q8 (ieval r i)) ≍ v i ∧ w (ieval q8 (ieval r i)) ≍ w i ∧ t (ieval q8 (ieval r i)) ≍ t i ∧ True) => have q29 := (fun (q10 : Obj.El (Arr I q6.obj))
        (q11 : ∀ (i : Obj.El I), v (ieval q8 (ieval q10 i)) ≍ v i ∧ w (ieval q8 (ieval q10 i)) ≍ w i ∧ t (ieval q8 (ieval q10 i)) ≍ t i ∧ True) => have q21 := (fun (q12 : Obj.El I → B.Obj) (q13 : Obj.El I → B.Obj) (q14 : q12 = q13) =>
        have q19 := (fun (q15 : (i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i))) (q12 i)) (q16 : (i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i))) (q12 i)) (q17 : q15 ≍ q16) => @Eq.ndrec ((i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i)))
        (q12 i)) q15 (fun t' => (∀ {y : (i : Obj.El I) → B.Pt (q12 i)}, Richly y → Richly fun i => (q15 i).invFun (y i)) ≍ ∀ {y : (i : Obj.El I) → B.Pt (q12 i)}, Richly y → Richly fun i => (t' i).invFun (y i)) (@HEq.refl Prop _) q16
        (@eq_of_heq _ q15 q16 q17) :); (@Eq.ndrec _ _ (fun w' => ∀ (t : (i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i))) (q12 i)) (t' : (i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i)))
        (w' i)), t ≍ t' → (∀ {y : (i : Obj.El I) → B.Pt (q12 i)}, Richly y → Richly fun i => (t i).invFun (y i)) ≍ ∀ {y : (i : Obj.El I) → B.Pt (w' i)}, Richly y → Richly fun i => (t' i).invFun (y i)) q19 _ q14 :) :); have q23 := (hoistAux
        (fun (q22 : Obj.El I) => And.left (q11 q22)) :); have q25 := (fun (q24 : Obj.El I) => And.left (And.right (q11 q24)) :); have q27 := (fun (q26 : Obj.El I) => And.left (And.right (And.right (q11 q26))) :); have q28 := (@Eq.ndrec
        (Obj.El I → A.Obj) (fun i => v (ieval q8 (ieval q10 i))) (fun v' => ∀ (w w' : Obj.El I → B.Obj), w = w' → ∀ (t : (i : Obj.El I) → Iso (v (ieval q8 (ieval q10 i))) (w i)) (t' : (i : Obj.El I) → Iso (v' i)
        (w' i)), t ≍ t' → (∀ {y : (i : Obj.El I) → B.Pt (w i)}, Richly y → Richly fun i => (t i).invFun (y i)) ≍ ∀ {y : (i : Obj.El I) → B.Pt (w' i)}, Richly y → Richly fun i => (t' i).invFun (y i)) q21 v (eq_of_heq q23) (fun i => w
        (ieval q8 (ieval q10 i))) w (eq_of_heq (hoistAux q25)) (fun i => t (ieval q8 (ieval q10 i))) t (hoistAux q27) :); (@Eq.mp _ _ (eq_of_heq q28) (@q0 q6 q8 q10) :) :); have q30 := (@Exists.casesOn _ _ (fun x =>
        ∀ {y : (i : Obj.El I) → B.Pt (w i)}, Richly y → Richly fun i => (t i).invFun (y i)) q9 q29 :); (@q30 :) :); have q32 := (@Exists.casesOn _ _ (fun x => ∀ {y : (i : Obj.El I) → B.Pt (w i)}, Richly y → Richly fun i => (t i).invFun
        (y i)) q7 q31 :); (@q32 :)
      have q34 := @Exists.casesOn _ _ (fun x => ∀ {y : (i : Obj.El I) → B.Pt (w i)}, Richly y → Richly fun i => (t i).invFun (y i)) q5 q33
      exact @q34); intro P r u)
  intro x
  exact (show Plot (fun p => t (r p)) by (set_option backward.isDefEq.respectTransparency false in
                                          have q1 := Plot.app (@legal_ieval_const P.obj I r P) (plot_id P)
                                          exact Plot.app (Petit.legal ht P) q1)).2.2 I u (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) =>
                                                                                                have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                                (GermKit.U.standard (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun
                                                                                                (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage u q10) =>
                                                                                                have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run i))
                                                                                                (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                                (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : Obj.El (Arr I P.obj)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run
                                                                                                (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q32 := (fun (q19 : Obj.El I) (q20 : Reidx q16.stage)
                                                                                                (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _
                                                                                                (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage)
                                                                                                (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                                (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :);
                                                                                                have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ u _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx
                                                                                                (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :);
                                                                                                have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj u q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                ρ.1.2 → ρ.2) (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :);
                                                                                                have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                (@ieval._proof_1 I P.obj q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval u q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i =>
                                                                                                ieval u i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :);
                                                                                                have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g => ∀ (i : Obj.El I), ieval u i = ieval g i)
                                                                                                (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2
                                                                                                (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _
                                                                                                (Arr I P.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q41 :) :);
                                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :)
                                                                                              exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) x

end

theorem legal_toFun : Legal (@toFun _ A B) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → ∀ (x_1 : Obj.El ↑I → B.Obj), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Iso (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).toFun from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v _hv w _hw i hi => (?_ : Plot fun i_1 => (i i_1).toFun)
  exact hi.1.1

theorem legal_invFun : Legal (@invFun _ A B) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → ∀ (x_1 : Obj.El ↑I → B.Obj), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Iso (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).invFun from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v _hv w _hw i hi => (?_ : Plot fun i_1 => (i i_1).invFun)
  exact hi.1.2

@[ext] theorem ext {i j : V.Iso W} (h : ∀ x, i x = j x) : i = j := by
  have k : i.invFun = j.invFun := funext fun _ =>
    i.embeds.injective (by rw [i.right_inv,h,j.right_inv])
  cases i; cases j
  cases k
  congr
  exact funext h

def refl (V : A.Obj) : V.Iso V :=
  ⟨fun x => x,fun x => x,fun _ => rfl,fun _ => rfl,
    ⟨fun _ _ => rfl,monotone_id,fun _ => rfl⟩,by exact fun I => plot_fun fun J r x a => ‹Plot x›,by exact fun I => plot_fun fun J r x a => ‹Plot x›,by 
                                                                                                                                           (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                            exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → A.Pt V) (q3 : Richly q2) => q3),by 
                                                                                                                                           (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                            exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → A.Pt V) (q3 : Richly q2) => q3)⟩

def symm (i : V.Iso W) : W.Iso V :=
  ⟨i.invFun,i.toFun,i.right_inv,i.left_inv,i.embeds.inverse i.right_inv,i.legal_inv,i.legal_to,i.rich_inv,i.rich_to⟩

def trans (i : V.Iso W) (j : W.Iso U) : V.Iso U :=
  ⟨fun x => j (i x),fun z => i.invFun (j.invFun z),
    fun x => (congrArg i.invFun (j.left_inv _)).trans (i.left_inv x),
    fun z => (congrArg j.toFun (i.right_inv _)).trans (j.right_inv z),
    i.embeds.then_embeds j.embeds,by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_toFun J) (legal_auto W J)) (legal_auto U J)) (legal_auto j J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_toFun J) (legal_auto V J)) (legal_auto W J)) (legal_auto i J)) ‹Plot x›),by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_invFun J) (legal_auto V J)) (legal_auto W J)) (legal_auto i J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_invFun J) (legal_auto W J)) (legal_auto U J)) (legal_auto j J)) ‹Plot x›),by 
                                                                                                                                                                                                                                                                                                                                                           (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                                                                                                                                                                                                                                            let q9 : (Space.{4}) := internalSpace Dyn
                                                                                                                                                                                                                                                                                                                                                            exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → A.Pt V) (q3 : Richly q2) => have q12 := (fun (q4 : Probe) => have q10 := (fun (q5 : Probe) (q6 : Obj.El (Arr q5.obj q4.obj)) (q7 : Obj.El q5.obj → Obj.El q1) (q8 : Plot q7) => @legal_auto _ _ _ (@allObj g B) W q5 :); (@plot_fun q4 (fun i => Obj.El q1) (fun i x => B.Obj) q9 B.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => B.lawObj) (fun i i_1 => W) q10 :) :); have q20 := (fun (q13 : Probe) => have q18 := (fun (q14 : Probe) (q15 : Obj.El (Arr q14.obj q13.obj)) (q16 : Obj.El q14.obj → Obj.El q1) (q17 : Plot q16) => @legal_auto _ _ _ (@allObj g C) U q14 :); (@plot_fun q13 (fun i => Obj.El q1) (fun i x => C.Obj) q9 C.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => C.lawObj) (fun i i_1 => U) q18 :) :); have q29 := (fun (q21 : Probe) => have q27 := (fun (q22 : Probe) (q23 : Obj.El (Arr q22.obj q21.obj)) (q24 : Obj.El q22.obj → Obj.El q1) (q25 : Plot q24) => @legal_auto _ _ _ (@instAllLegal g B W C U) j q22 :); (@plot_fun q21 (fun i => Obj.El q1) (fun i x => Iso W U) q9 (space B C) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => j) q27 :) :); have q30 := (Petit.of_knotted (@Knotted.const q1 (Iso W U) j) q29 :); have q38 := (fun (q31 : Probe) => have q36 := (fun (q32 : Probe) (q33 : Obj.El (Arr q32.obj q31.obj)) (q34 : Obj.El q32.obj → Obj.El q1) (q35 : Plot q34) => @legal_auto _ _ _ (@allObj g A) V q32 :); (@plot_fun q31 (fun i => Obj.El q1) (fun i x => A.Obj) q9 A.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => V) q36 :) :); have q47 := (fun (q39 : Probe) => have q45 := (fun (q40 : Probe) (q41 : Obj.El (Arr q40.obj q39.obj)) (q42 : Obj.El q40.obj → Obj.El q1) (q43 : Plot q42) => @legal_auto _ _ _ (@instAllLegal g A V B W) i q40 :); (@plot_fun q39 (fun i => Obj.El q1) (fun i x => Iso V W) q9 (space A B) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i_1 i_2 => i) q45 :) :); have q48 := (Petit.of_knotted (@Knotted.const q1 (Iso V W) i) q47 :); have q49 := (rich_toFun (Petit.of_knotted (@Knotted.const q1 A.Obj V) q38) (Petit.of_knotted (@Knotted.const q1 B.Obj W) q12) q48 q3 :); (rich_toFun (Petit.of_knotted (@Knotted.const q1 B.Obj W) q12) (Petit.of_knotted (@Knotted.const q1 C.Obj U) q20) q30 q49 :)),by 
                                                                                                                                                                                                                                                                                                                                                           (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                                                                                                                                                                                                                                            let q9 : (Space.{4}) := internalSpace Dyn
                                                                                                                                                                                                                                                                                                                                                            exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → C.Pt U) (q3 : Richly q2) => have q12 := (fun (q4 : Probe) => have q10 := (fun (q5 : Probe) (q6 : Obj.El (Arr q5.obj q4.obj)) (q7 : Obj.El q5.obj → Obj.El q1) (q8 : Plot q7) => @legal_auto _ _ _ (@allObj g A) V q5 :); (@plot_fun q4 (fun i => Obj.El q1) (fun i x => A.Obj) q9 A.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => V) q10 :) :); have q20 := (fun (q13 : Probe) => have q18 := (fun (q14 : Probe) (q15 : Obj.El (Arr q14.obj q13.obj)) (q16 : Obj.El q14.obj → Obj.El q1) (q17 : Plot q16) => @legal_auto _ _ _ (@allObj g B) W q14 :); (@plot_fun q13 (fun i => Obj.El q1) (fun i x => B.Obj) q9 B.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => B.lawObj) (fun i i_1 => W) q18 :) :); have q29 := (fun (q21 : Probe) => have q27 := (fun (q22 : Probe) (q23 : Obj.El (Arr q22.obj q21.obj)) (q24 : Obj.El q22.obj → Obj.El q1) (q25 : Plot q24) => @legal_auto _ _ _ (@instAllLegal g A V B W) i q22 :); (@plot_fun q21 (fun i => Obj.El q1) (fun i x => Iso V W) q9 (space A B) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i_1 i_2 => i) q27 :) :); have q30 := (Petit.of_knotted (@Knotted.const q1 (Iso V W) i) q29 :); have q38 := (fun (q31 : Probe) => have q36 := (fun (q32 : Probe) (q33 : Obj.El (Arr q32.obj q31.obj)) (q34 : Obj.El q32.obj → Obj.El q1) (q35 : Plot q34) => @legal_auto _ _ _ (@allObj g C) U q32 :); (@plot_fun q31 (fun i => Obj.El q1) (fun i x => C.Obj) q9 C.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => C.lawObj) (fun i i_1 => U) q36 :) :); have q47 := (fun (q39 : Probe) => have q45 := (fun (q40 : Probe) (q41 : Obj.El (Arr q40.obj q39.obj)) (q42 : Obj.El q40.obj → Obj.El q1) (q43 : Plot q42) => @legal_auto _ _ _ (@instAllLegal g B W C U) j q40 :); (@plot_fun q39 (fun i => Obj.El q1) (fun i x => Iso W U) q9 (space B C) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => j) q45 :) :); have q48 := (Petit.of_knotted (@Knotted.const q1 (Iso W U) j) q47 :); have q49 := (rich_invFun (Petit.of_knotted (@Knotted.const q1 B.Obj W) q20) (Petit.of_knotted (@Knotted.const q1 C.Obj U) q38) q48 q3 :); (rich_invFun (Petit.of_knotted (@Knotted.const q1 A.Obj V) q12) (Petit.of_knotted (@Knotted.const q1 B.Obj W) q20) q30 q49 :))⟩

theorem legal_refl : Legal (@refl _ A) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → Plot fun i => refl (x i) from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I v hv => (?_ : Plot fun i => refl (v i))
  apply plot <;> dsimp only [refl] <;> (first
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           have q5 := fun (q1 : Probe) (q2 : Obj.El (Arr q1.obj I.obj)) (q3 : (j : Obj.El q1.obj) → A.Pt (v (ieval q2 j))) (q4 : Plot q3) => q4
                                           exact @plot_fun I (fun i => A.Pt (v i)) (fun i x => A.Pt (v i)) A.ptSpace A.ptSpace (fun i => A.lawPt (v i)) (fun i x => A.lawPt (v i)) (fun i x => x) q5)
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           exact fun (q1 : NSA.Obj) (q2 : Obj.El (Arr q1 I.obj)) (q3 : (j : Obj.El q1) → A.Pt (v (ieval q2 j))) (q4 : Richly q3) => q4))

theorem legal_symm : Legal (fun (v : A.Obj) (w : B.Obj) (i : v.Iso w) => i.symm) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → ∀ (x_1 : Obj.El ↑I → B.Obj), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Iso (x i) (x_1 i)), Plot x_2 → Plot fun i => symm (x_2 i) from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv w hw i hi => (?_ : Plot fun i_1 => symm (i i_1))
  apply plot <;> dsimp only [symm] <;> (first
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           have q1 := Plot.app (Plot.app (@legal_invFun g A B I) hv) hw
                                           exact Plot.app q1 hi)
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           exact Plot.app (Plot.app (Plot.app (@legal_toFun g A B I) hv) hw) hi)
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           exact fun (q1 : NSA.Obj) (q2 : Obj.El (Arr q1 I.obj)) (q3 : (j : Obj.El q1) → B.Pt (w (ieval q2 j))) (q4 : Richly q3) => have q9 := (fun (q5 : Obj.El q1) (q6 : Obj.El q1)
                                             (q7 : ieval q2 q5 ≍ ieval q2 q6) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q5) (fun i' => v (ieval q2 q5) ≍ v i') (@HEq.refl A.Obj (v (ieval q2 q5))) (ieval q2 q6) (eq_of_heq q7) :);
                                             have q11 := (@RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 q1 I.obj q2) (@RichMeta.internal_push q1 _ _ _ _ _ (@isInternal_const q1 _ _) (@IsInternal.boxed q1 q1 _ (@IsInternal.id q1))) :);
                                             have q12 := (@Boxed.petit _ _ (fun (q10 : Obj.El q1) => Probe.test I) (ieval q2) q11 (@Knotted.const q1 NSA.Obj I.obj) :); have q13 := (RichMeta.Knot.plug (OnKernel.all q9)
                                             (Petit.knotted q12) :); have q22 := (fun (q14 : Probe) => have q20 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q14.obj)) (q17 : Obj.El q15.obj → Obj.El q1) (q18 : Plot q17) =>
                                             have q19 := (Plot.app (@legal_ieval_const q1 I.obj q2 q15) q18 :); (Plot.app (Plot.asLegal hv q15) q19 :) :); (@plot_fun q14 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace
                                             (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => v (ieval q2 i_1)) q20 :) :); have q27 := (fun (q23 : Obj.El q1) (q24 : Obj.El q1)
                                             (q25 : ieval q2 q23 ≍ ieval q2 q24) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q23) (fun i' => w (ieval q2 q23) ≍ w i') (@HEq.refl B.Obj (w (ieval q2 q23))) (ieval q2 q24) (eq_of_heq q25) :);
                                             have q28 := (RichMeta.Knot.plug (OnKernel.all q27) (Petit.knotted q12) :); have q37 := (fun (q29 : Probe) => have q35 := (fun (q30 : Probe) (q31 : Obj.El (Arr q30.obj q29.obj))
                                             (q32 : Obj.El q30.obj → Obj.El q1) (q33 : Plot q32) => have q34 := (Plot.app (@legal_ieval_const q1 I.obj q2 q30) q33 :); (Plot.app (Plot.asLegal hw q30) q34 :) :); (@plot_fun q29 (fun i =>
                                             Obj.El q1) (fun i x => B.Obj) (internalSpace Dyn) B.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => B.lawObj) (fun i i_1 => w (ieval q2 i_1)) q35 :) :); have q43 := (fun
                                             (q38 : Obj.El q1) (q39 : Obj.El q1) (q40 : ieval q2 q38 ≍ ieval q2 q39) => have q41 := (@HEq.refl (Iso (v (ieval q2 q38)) (w (ieval q2 q38))) (i (ieval q2 q38)) :); (@Eq.ndrec (Obj.El I.obj)
                                             (ieval q2 q38) (fun i' => i (ieval q2 q38) ≍ i i') q41 (ieval q2 q39) (eq_of_heq q40) :) :); have q44 := (RichMeta.Knot.plug (OnKernel.all q43) (Petit.knotted q12) :); have q53 := (fun
                                             (q45 : Probe) => have q51 := (fun (q46 : Probe) (q47 : Obj.El (Arr q46.obj q45.obj)) (q48 : Obj.El q46.obj → Obj.El q1) (q49 : Plot q48) => have q50 := (Plot.app
                                             (@legal_ieval_const q1 I.obj q2 q46) q49 :); (Plot.app (Plot.asLegal hi q46) q50 :) :); (@plot_fun q45 (fun i => Obj.El q1) (fun i x => Iso (v (ieval q2 x)) (w (ieval q2 x))) (internalSpace Dyn)
                                             (space A B) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i_1 i_2 => i (ieval q2 i_2)) q51 :) :);
                                             (rich_invFun (Petit.of_knotted q13 q22) (Petit.of_knotted q28 q37) (Petit.of_knotted q44 q53) q4 :))
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           exact fun (q1 : NSA.Obj) (q2 : Obj.El (Arr q1 I.obj)) (q3 : (j : Obj.El q1) → A.Pt (v (ieval q2 j))) (q4 : Richly q3) => have q9 := (fun (q5 : Obj.El q1) (q6 : Obj.El q1)
                                             (q7 : ieval q2 q5 ≍ ieval q2 q6) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q5) (fun i' => v (ieval q2 q5) ≍ v i') (@HEq.refl A.Obj (v (ieval q2 q5))) (ieval q2 q6) (eq_of_heq q7) :);
                                             have q11 := (@RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 q1 I.obj q2) (@RichMeta.internal_push q1 _ _ _ _ _ (@isInternal_const q1 _ _) (@IsInternal.boxed q1 q1 _ (@IsInternal.id q1))) :);
                                             have q12 := (@Boxed.petit _ _ (fun (q10 : Obj.El q1) => Probe.test I) (ieval q2) q11 (@Knotted.const q1 NSA.Obj I.obj) :); have q13 := (RichMeta.Knot.plug (OnKernel.all q9)
                                             (Petit.knotted q12) :); have q22 := (fun (q14 : Probe) => have q20 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q14.obj)) (q17 : Obj.El q15.obj → Obj.El q1) (q18 : Plot q17) =>
                                             have q19 := (Plot.app (@legal_ieval_const q1 I.obj q2 q15) q18 :); (Plot.app (Plot.asLegal hv q15) q19 :) :); (@plot_fun q14 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace
                                             (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => v (ieval q2 i_1)) q20 :) :); have q27 := (fun (q23 : Obj.El q1) (q24 : Obj.El q1)
                                             (q25 : ieval q2 q23 ≍ ieval q2 q24) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q23) (fun i' => w (ieval q2 q23) ≍ w i') (@HEq.refl B.Obj (w (ieval q2 q23))) (ieval q2 q24) (eq_of_heq q25) :);
                                             have q28 := (RichMeta.Knot.plug (OnKernel.all q27) (Petit.knotted q12) :); have q37 := (fun (q29 : Probe) => have q35 := (fun (q30 : Probe) (q31 : Obj.El (Arr q30.obj q29.obj))
                                             (q32 : Obj.El q30.obj → Obj.El q1) (q33 : Plot q32) => have q34 := (Plot.app (@legal_ieval_const q1 I.obj q2 q30) q33 :); (Plot.app (Plot.asLegal hw q30) q34 :) :); (@plot_fun q29 (fun i =>
                                             Obj.El q1) (fun i x => B.Obj) (internalSpace Dyn) B.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => B.lawObj) (fun i i_1 => w (ieval q2 i_1)) q35 :) :); have q43 := (fun
                                             (q38 : Obj.El q1) (q39 : Obj.El q1) (q40 : ieval q2 q38 ≍ ieval q2 q39) => have q41 := (@HEq.refl (Iso (v (ieval q2 q38)) (w (ieval q2 q38))) (i (ieval q2 q38)) :); (@Eq.ndrec (Obj.El I.obj)
                                             (ieval q2 q38) (fun i' => i (ieval q2 q38) ≍ i i') q41 (ieval q2 q39) (eq_of_heq q40) :) :); have q44 := (RichMeta.Knot.plug (OnKernel.all q43) (Petit.knotted q12) :); have q53 := (fun
                                             (q45 : Probe) => have q51 := (fun (q46 : Probe) (q47 : Obj.El (Arr q46.obj q45.obj)) (q48 : Obj.El q46.obj → Obj.El q1) (q49 : Plot q48) => have q50 := (Plot.app
                                             (@legal_ieval_const q1 I.obj q2 q46) q49 :); (Plot.app (Plot.asLegal hi q46) q50 :) :); (@plot_fun q45 (fun i => Obj.El q1) (fun i x => Iso (v (ieval q2 x)) (w (ieval q2 x))) (internalSpace Dyn)
                                             (space A B) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i_1 i_2 => i (ieval q2 i_2)) q51 :) :);
                                             (rich_toFun (Petit.of_knotted q13 q22) (Petit.of_knotted q28 q37) (Petit.of_knotted q44 q53) q4 :)))

theorem legal_trans : Legal (fun (v : A.Obj) (w : B.Obj) (u : C.Obj)
    (i : v.Iso w) (j : w.Iso u) => i.trans j) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → ∀ (x_1 : Obj.El ↑I → B.Obj), Plot x_1 → ∀ (x_2 : Obj.El ↑I → C.Obj), Plot x_2 → ∀ (x_3 : (i : Obj.El ↑I) → Iso (x i) (x_1 i)), Plot x_3 → ∀ (x_4 : (i : Obj.El ↑I) → Iso (x_1 i)
    (x_2 i)), Plot x_4 → Plot fun i => trans (x_3 i) (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => h J_4 (fun j => x
    (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) (fun j => x_3 (ieval r_3 j)) (Plot.reindex ‹Plot x_3› r_3) x_4 ‹Plot x_4›
  refine fun I v hv w hw z hz i hi j hj => (?_ : Plot fun i_1 => trans (i i_1) (j i_1))
  apply plot <;> dsimp only [trans] <;> (first
                                         | (set_option backward.isDefEq.respectTransparency false in
                                            have q10 := fun (q1 : Probe) (q2 : Obj.El (Arr q1.obj I.obj)) (q3 : (j : Obj.El q1.obj) → A.Pt (v (ieval q2 j))) (q4 : Plot q3) => have q5 := (Plot.app (@legal_ieval_const q1.obj I.obj q2 q1)
                                              (plot_id q1) :); have q6 := (Plot.app (@legal_toFun g B C q1) (Plot.app (Plot.asLegal hw q1) q5) :); have q7 := (Plot.app (Plot.app q6 (Plot.app (Plot.asLegal hz q1) q5)) (Plot.app
                                              (Plot.asLegal hj q1) q5) :); have q8 := (Plot.app (@legal_toFun g A B q1) (Plot.app (Plot.asLegal hv q1) q5) :); have q9 := (Plot.app (Plot.app q8 (Plot.app (Plot.asLegal hw q1) q5)) (Plot.app
                                              (Plot.asLegal hi q1) q5) :); (Plot.app q7 (Plot.app q9 q4) :)
                                            exact @plot_fun I (fun i => A.Pt (v i)) (fun i x => C.Pt (z i)) A.ptSpace C.ptSpace (fun i => A.lawPt (v i)) (fun i x => C.lawPt (z i)) (fun i_1 x => (j i_1).toFun ((i i_1).toFun x)) q10)
                                         | (set_option backward.isDefEq.respectTransparency false in
                                            have q10 := fun (q1 : Probe) (q2 : Obj.El (Arr q1.obj I.obj)) (q3 : (j : Obj.El q1.obj) → C.Pt (z (ieval q2 j))) (q4 : Plot q3) => have q5 := (Plot.app (@legal_ieval_const q1.obj I.obj q2 q1)
                                              (plot_id q1) :); have q6 := (Plot.app (@legal_invFun g A B q1) (Plot.app (Plot.asLegal hv q1) q5) :); have q7 := (Plot.app (Plot.app q6 (Plot.app (Plot.asLegal hw q1) q5)) (Plot.app
                                              (Plot.asLegal hi q1) q5) :); have q8 := (Plot.app (@legal_invFun g B C q1) (Plot.app (Plot.asLegal hw q1) q5) :); have q9 := (Plot.app (Plot.app q8 (Plot.app (Plot.asLegal hz q1) q5)) (Plot.app
                                              (Plot.asLegal hj q1) q5) :); (Plot.app q7 (Plot.app q9 q4) :)
                                            exact @plot_fun I (fun i => C.Pt (z i)) (fun i x => A.Pt (v i)) C.ptSpace A.ptSpace (fun i => C.lawPt (z i)) (fun i x => A.lawPt (v i)) (fun i_1 z_1 => (i i_1).invFun ((j i_1).invFun z_1)) q10)
                                         | (set_option backward.isDefEq.respectTransparency false in
                                            let q19 : (Space.{4}) := internalSpace Dyn
                                            exact fun (q1 : NSA.Obj) (q2 : Obj.El (Arr q1 I.obj)) (q3 : (j : Obj.El q1) → A.Pt (v (ieval q2 j))) (q4 : Richly q3) => have q9 := (fun (q5 : Obj.El q1) (q6 : Obj.El q1)
                                              (q7 : ieval q2 q5 ≍ ieval q2 q6) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q5) (fun i' => w (ieval q2 q5) ≍ w i') (@HEq.refl B.Obj (w (ieval q2 q5))) (ieval q2 q6) (eq_of_heq q7) :);
                                              have q11 := (@RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 q1 I.obj q2) (@RichMeta.internal_push q1 _ _ _ _ _ (@isInternal_const q1 _ _) (@IsInternal.boxed q1 q1 _ (@IsInternal.id q1))) :);
                                              have q12 := (@Boxed.petit _ _ (fun (q10 : Obj.El q1) => Probe.test I) (ieval q2) q11 (@Knotted.const q1 NSA.Obj I.obj) :); have q13 := (RichMeta.Knot.plug (OnKernel.all q9)
                                              (Petit.knotted q12) :); have q23 := (fun (q14 : Probe) => have q21 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q14.obj)) (q17 : Obj.El q15.obj → Obj.El q1) (q18 : Plot q17) =>
                                              have q20 := (Plot.app (@legal_ieval_const q1 I.obj q2 q15) q18 :); (Plot.app (Plot.asLegal hw q15) q20 :) :); (@plot_fun q14 (fun i => Obj.El q1) (fun i x => B.Obj) q19 B.objSpace (fun i =>
                                              instLawElInternalSpaceDyn q1) (fun i x => B.lawObj) (fun i i_1 => w (ieval q2 i_1)) q21 :) :); have q28 := (fun (q24 : Obj.El q1) (q25 : Obj.El q1) (q26 : ieval q2 q24 ≍ ieval q2 q25) =>
                                              @Eq.ndrec (Obj.El I.obj) (ieval q2 q24) (fun i' => z (ieval q2 q24) ≍ z i') (@HEq.refl C.Obj (z (ieval q2 q24))) (ieval q2 q25) (eq_of_heq q26) :); have q29 := (RichMeta.Knot.plug
                                              (OnKernel.all q28) (Petit.knotted q12) :); have q38 := (fun (q30 : Probe) => have q36 := (fun (q31 : Probe) (q32 : Obj.El (Arr q31.obj q30.obj)) (q33 : Obj.El q31.obj → Obj.El q1)
                                              (q34 : Plot q33) => have q35 := (Plot.app (@legal_ieval_const q1 I.obj q2 q31) q34 :); (Plot.app (Plot.asLegal hz q31) q35 :) :); (@plot_fun q30 (fun i => Obj.El q1) (fun i x =>
                                              C.Obj) q19 C.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => C.lawObj) (fun i i_1 => z (ieval q2 i_1)) q36 :) :); have q44 := (fun (q39 : Obj.El q1) (q40 : Obj.El q1)
                                              (q41 : ieval q2 q39 ≍ ieval q2 q40) => have q42 := (@HEq.refl (Iso (w (ieval q2 q39)) (z (ieval q2 q39))) (j (ieval q2 q39)) :); (@Eq.ndrec (Obj.El I.obj) (ieval q2 q39) (fun i' => j
                                              (ieval q2 q39) ≍ j i') q42 (ieval q2 q40) (eq_of_heq q41) :) :); have q45 := (RichMeta.Knot.plug (OnKernel.all q44) (Petit.knotted q12) :); have q54 := (fun (q46 : Probe) => have q52 := (fun
                                              (q47 : Probe) (q48 : Obj.El (Arr q47.obj q46.obj)) (q49 : Obj.El q47.obj → Obj.El q1) (q50 : Plot q49) => have q51 := (Plot.app (@legal_ieval_const q1 I.obj q2 q47) q50 :); (Plot.app
                                              (Plot.asLegal hj q47) q51 :) :); (@plot_fun q46 (fun i => Obj.El q1) (fun i x => Iso (w (ieval q2 x)) (z (ieval q2 x))) q19 (space B C) (fun i => instLawElInternalSpaceDyn q1) (fun i x =>
                                              instLawSpace) (fun i i_1 => j (ieval q2 i_1)) q52 :) :); have q59 := (fun (q55 : Obj.El q1) (q56 : Obj.El q1) (q57 : ieval q2 q55 ≍ ieval q2 q56) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q55)
                                              (fun i' => v (ieval q2 q55) ≍ v i') (@HEq.refl A.Obj (v (ieval q2 q55))) (ieval q2 q56) (eq_of_heq q57) :); have q60 := (RichMeta.Knot.plug (OnKernel.all q59) (Petit.knotted q12) :);
                                              have q69 := (fun (q61 : Probe) => have q67 := (fun (q62 : Probe) (q63 : Obj.El (Arr q62.obj q61.obj)) (q64 : Obj.El q62.obj → Obj.El q1) (q65 : Plot q64) => have q66 := (Plot.app
                                              (@legal_ieval_const q1 I.obj q2 q62) q65 :); (Plot.app (Plot.asLegal hv q62) q66 :) :); (@plot_fun q61 (fun i => Obj.El q1) (fun i x => A.Obj) q19 A.objSpace (fun i =>
                                              instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => v (ieval q2 i_1)) q67 :) :); have q75 := (fun (q70 : Obj.El q1) (q71 : Obj.El q1) (q72 : ieval q2 q70 ≍ ieval q2 q71) =>
                                              have q73 := (@HEq.refl (Iso (v (ieval q2 q70)) (w (ieval q2 q70))) (i (ieval q2 q70)) :); (@Eq.ndrec (Obj.El I.obj) (ieval q2 q70) (fun i' => i (ieval q2 q70) ≍ i i') q73 (ieval q2 q71)
                                              (eq_of_heq q72) :) :); have q76 := (RichMeta.Knot.plug (OnKernel.all q75) (Petit.knotted q12) :); have q85 := (fun (q77 : Probe) => have q83 := (fun (q78 : Probe) (q79 : Obj.El
                                              (Arr q78.obj q77.obj)) (q80 : Obj.El q78.obj → Obj.El q1) (q81 : Plot q80) => have q82 := (Plot.app (@legal_ieval_const q1 I.obj q2 q78) q81 :); (Plot.app (Plot.asLegal hi q78) q82 :) :);
                                              (@plot_fun q77 (fun i => Obj.El q1) (fun i x => Iso (v (ieval q2 x)) (w (ieval q2 x))) q19 (space A B) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i_1 i_2 => i
                                              (ieval q2 i_2)) q83 :) :); have q86 := (rich_toFun (Petit.of_knotted q60 q69) (Petit.of_knotted q13 q23) (Petit.of_knotted q76 q85) q4 :);
                                              (rich_toFun (Petit.of_knotted q13 q23) (Petit.of_knotted q29 q38) (Petit.of_knotted q45 q54) q86 :))
                                         | (set_option backward.isDefEq.respectTransparency false in
                                            let q19 : (Space.{4}) := internalSpace Dyn
                                            exact fun (q1 : NSA.Obj) (q2 : Obj.El (Arr q1 I.obj)) (q3 : (j : Obj.El q1) → C.Pt (z (ieval q2 j))) (q4 : Richly q3) => have q9 := (fun (q5 : Obj.El q1) (q6 : Obj.El q1)
                                              (q7 : ieval q2 q5 ≍ ieval q2 q6) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q5) (fun i' => v (ieval q2 q5) ≍ v i') (@HEq.refl A.Obj (v (ieval q2 q5))) (ieval q2 q6) (eq_of_heq q7) :);
                                              have q11 := (@RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 q1 I.obj q2) (@RichMeta.internal_push q1 _ _ _ _ _ (@isInternal_const q1 _ _) (@IsInternal.boxed q1 q1 _ (@IsInternal.id q1))) :);
                                              have q12 := (@Boxed.petit _ _ (fun (q10 : Obj.El q1) => Probe.test I) (ieval q2) q11 (@Knotted.const q1 NSA.Obj I.obj) :); have q13 := (RichMeta.Knot.plug (OnKernel.all q9)
                                              (Petit.knotted q12) :); have q23 := (fun (q14 : Probe) => have q21 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q14.obj)) (q17 : Obj.El q15.obj → Obj.El q1) (q18 : Plot q17) =>
                                              have q20 := (Plot.app (@legal_ieval_const q1 I.obj q2 q15) q18 :); (Plot.app (Plot.asLegal hv q15) q20 :) :); (@plot_fun q14 (fun i => Obj.El q1) (fun i x => A.Obj) q19 A.objSpace (fun i =>
                                              instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => v (ieval q2 i_1)) q21 :) :); have q28 := (fun (q24 : Obj.El q1) (q25 : Obj.El q1) (q26 : ieval q2 q24 ≍ ieval q2 q25) =>
                                              @Eq.ndrec (Obj.El I.obj) (ieval q2 q24) (fun i' => w (ieval q2 q24) ≍ w i') (@HEq.refl B.Obj (w (ieval q2 q24))) (ieval q2 q25) (eq_of_heq q26) :); have q29 := (RichMeta.Knot.plug
                                              (OnKernel.all q28) (Petit.knotted q12) :); have q38 := (fun (q30 : Probe) => have q36 := (fun (q31 : Probe) (q32 : Obj.El (Arr q31.obj q30.obj)) (q33 : Obj.El q31.obj → Obj.El q1)
                                              (q34 : Plot q33) => have q35 := (Plot.app (@legal_ieval_const q1 I.obj q2 q31) q34 :); (Plot.app (Plot.asLegal hw q31) q35 :) :); (@plot_fun q30 (fun i => Obj.El q1) (fun i x =>
                                              B.Obj) q19 B.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => B.lawObj) (fun i i_1 => w (ieval q2 i_1)) q36 :) :); have q44 := (fun (q39 : Obj.El q1) (q40 : Obj.El q1)
                                              (q41 : ieval q2 q39 ≍ ieval q2 q40) => have q42 := (@HEq.refl (Iso (v (ieval q2 q39)) (w (ieval q2 q39))) (i (ieval q2 q39)) :); (@Eq.ndrec (Obj.El I.obj) (ieval q2 q39) (fun i' => i
                                              (ieval q2 q39) ≍ i i') q42 (ieval q2 q40) (eq_of_heq q41) :) :); have q45 := (RichMeta.Knot.plug (OnKernel.all q44) (Petit.knotted q12) :); have q54 := (fun (q46 : Probe) => have q52 := (fun
                                              (q47 : Probe) (q48 : Obj.El (Arr q47.obj q46.obj)) (q49 : Obj.El q47.obj → Obj.El q1) (q50 : Plot q49) => have q51 := (Plot.app (@legal_ieval_const q1 I.obj q2 q47) q50 :); (Plot.app
                                              (Plot.asLegal hi q47) q51 :) :); (@plot_fun q46 (fun i => Obj.El q1) (fun i x => Iso (v (ieval q2 x)) (w (ieval q2 x))) q19 (space A B) (fun i => instLawElInternalSpaceDyn q1) (fun i x =>
                                              instLawSpace) (fun i_1 i_2 => i (ieval q2 i_2)) q52 :) :); have q59 := (fun (q55 : Obj.El q1) (q56 : Obj.El q1) (q57 : ieval q2 q55 ≍ ieval q2 q56) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q55)
                                              (fun i' => z (ieval q2 q55) ≍ z i') (@HEq.refl C.Obj (z (ieval q2 q55))) (ieval q2 q56) (eq_of_heq q57) :); have q60 := (RichMeta.Knot.plug (OnKernel.all q59) (Petit.knotted q12) :);
                                              have q69 := (fun (q61 : Probe) => have q67 := (fun (q62 : Probe) (q63 : Obj.El (Arr q62.obj q61.obj)) (q64 : Obj.El q62.obj → Obj.El q1) (q65 : Plot q64) => have q66 := (Plot.app
                                              (@legal_ieval_const q1 I.obj q2 q62) q65 :); (Plot.app (Plot.asLegal hz q62) q66 :) :); (@plot_fun q61 (fun i => Obj.El q1) (fun i x => C.Obj) q19 C.objSpace (fun i =>
                                              instLawElInternalSpaceDyn q1) (fun i x => C.lawObj) (fun i i_1 => z (ieval q2 i_1)) q67 :) :); have q75 := (fun (q70 : Obj.El q1) (q71 : Obj.El q1) (q72 : ieval q2 q70 ≍ ieval q2 q71) =>
                                              have q73 := (@HEq.refl (Iso (w (ieval q2 q70)) (z (ieval q2 q70))) (j (ieval q2 q70)) :); (@Eq.ndrec (Obj.El I.obj) (ieval q2 q70) (fun i' => j (ieval q2 q70) ≍ j i') q73 (ieval q2 q71)
                                              (eq_of_heq q72) :) :); have q76 := (RichMeta.Knot.plug (OnKernel.all q75) (Petit.knotted q12) :); have q85 := (fun (q77 : Probe) => have q83 := (fun (q78 : Probe) (q79 : Obj.El
                                              (Arr q78.obj q77.obj)) (q80 : Obj.El q78.obj → Obj.El q1) (q81 : Plot q80) => have q82 := (Plot.app (@legal_ieval_const q1 I.obj q2 q78) q81 :); (Plot.app (Plot.asLegal hj q78) q82 :) :);
                                              (@plot_fun q77 (fun i => Obj.El q1) (fun i x => Iso (w (ieval q2 x)) (z (ieval q2 x))) q19 (space B C) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => j
                                              (ieval q2 i_1)) q83 :) :); have q86 := (rich_invFun (Petit.of_knotted q29 q38) (Petit.of_knotted q60 q69) (Petit.of_knotted q76 q85) q4 :);
                                              (rich_invFun (Petit.of_knotted q13 q23) (Petit.of_knotted q29 q38) (Petit.of_knotted q45 q54) q86 :)))

variable (i : V.Iso W) (X Y : V.Pt)

@[simp] theorem refl_apply : refl V X = X := rfl

@[simp] theorem trans_apply (j : W.Iso U) : i.trans j X = j (i X) := rfl

@[simp] theorem symm_symm : i.symm.symm = i := rfl

@[simp] theorem symm_apply : i.symm (i X) = X := i.left_inv X

@[simp] theorem apply_symm (Z : W.Pt) : i (i.symm Z) = Z := i.right_inv Z

theorem bijective : Function.Bijective i :=
  ⟨i.embeds.injective,fun y => ⟨_,i.right_inv y⟩⟩

@[simp] theorem inj : i X = i Y ↔ X = Y := i.bijective.1.eq_iff

include i in
theorem mass : W.mass = V.mass := i.embeds.mass

theorem map_add : i (X + Y) = i X + i Y := i.embeds.add ..
theorem map_smul (a : g.R) : i (a • X) = a • i X := i.embeds.smul ..
theorem map_shift (a : g.R) : i (X.shift a) = (i X).shift a := i.embeds.shift ..
theorem map_seg (a : g.R) : i (X.seg Y a) = (i X).seg (i Y) a := i.embeds.seg ..
theorem map_sup : i (X ⊔ Y) = i X ⊔ i Y := i.embeds.sup ..
theorem map_inf : i (X ⊓ Y) = i X ⊓ i Y := i.embeds.inf ..
theorem map_clip (a : g.R) : i (X.clip a) = (i X).clip a := i.embeds.clip ..

@[simp] theorem map_zero : i 0 = 0 := i.embeds.zero
@[simp] theorem map_const (a : g.R) : i (V.const a) = W.const a := i.embeds.const _
@[simp] theorem le_iff : i X ≤ i Y ↔ X ≤ Y := i.embeds.le_iff ..
@[simp] theorem box (a : g.R) : (i X).box a ↔ X.box a := i.embeds.box ..
@[simp] theorem tr : (i X).tr = X.tr := i.embeds.tr _
@[simp] theorem norm : (i X).norm = X.norm := i.embeds.norm _
@[simp] theorem pair : (i X).pair (i Y) = X.pair Y := i.embeds.pair ..
@[simp] theorem d : (i X).d (i Y) = X.d Y := i.embeds.d ..
@[simp] theorem d₁ : (i X).d₁ (i Y) = X.d₁ Y := i.embeds.d₁ ..
@[simp] theorem owe (a : g.R) : (i X).owe (i Y) a = X.owe Y a := i.embeds.owe ..
@[simp] theorem tail (a : g.R) : (i X).tail (i Y) a = X.tail Y a := i.embeds.tail ..

instance : Group V.Aut where
  one := refl V
  mul i j := j.trans i
  inv i := i.symm
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl
  inv_mul_cancel i := ext i.symm_apply

instance : MulAction V.Aut V.Pt where
  smul i x := i x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem one_apply : (1 : V.Aut) X = X := rfl
theorem mul_apply (j k : V.Aut) : (j*k) X = j (k X) := rfl
theorem inv_eq (j : V.Aut) : j⁻¹ = j.symm := rfl
@[simp] theorem inv_apply_apply (j : V.Aut) : j⁻¹ (j X) = X := j.symm_apply _
@[simp] theorem apply_inv_apply (j : V.Aut) : j (j⁻¹ X) = X := j.apply_symm _
@[simp] theorem smul_eq (j : V.Aut) : j • X = j X := rfl

theorem legal_one : Legal (fun v : A.Obj => (1 : v.Aut)) := legal_refl

theorem legal_mul : Legal (fun (v : A.Obj) (j k : v.Aut) => j * k) := by
  change Legal (fun (v : A.Obj) (j k : v.Aut) => k.trans j)
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              plot_fun fun J_2 r_1 x_2 a =>
                Plot.app
                  (Plot.app
                    (Plot.app
                      (Plot.app
                        (Plot.app (legal_trans J_2)
                          (Plot.app (Plot.asLegal ‹Plot x› J_2)
                            (Plot.app (legal_ieval_const r J_2)
                              (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                        (Plot.app (Plot.asLegal ‹Plot x› J_2)
                          (Plot.app (legal_ieval_const r J_2)
                            (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                      (Plot.app (Plot.asLegal ‹Plot x› J_2)
                        (Plot.app (legal_ieval_const r J_2)
                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                    ‹Plot x_2›)
                  (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                    (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))

theorem legal_inverse : Legal (fun (v : A.Obj) (j : v.Aut) => j⁻¹) := by
  simp only [inv_eq]; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (legal_symm J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›

theorem legal_smul : Legal (fun (v : A.Obj) (j : v.Aut) (x : v.Pt) => j • x) := by
  simp only [smul_eq]; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_toFun J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
    (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›

theorem rich_smul {I : NSA.Obj.{3}} {v : I → A.Obj} {j : ∀ i, (v i).Aut}
    {x : ∀ i, (v i).Pt} (hv : Petit v) (hj : Petit j) (hx : Richly x) :
    Richly (fun i => j i • x i) := rich_toFun hv hv hj hx

end Iso
end Obj
end OAI.NumberTheory.RankCircuits.Arena
