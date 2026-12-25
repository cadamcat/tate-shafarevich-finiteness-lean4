-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Hop.Cuff
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Hop

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop.Cert

variable (C : Cert A)

open Filter Topology

def shift (i : C.I) (h : ℝ) :=
  h • dir (A.sz (C.z i)).solid.choose

lemma shift_in (i : C.I) {h} (hh : 0 < h) :
    C.shift i h ∈ interior (A.sz (C.z i)).cone :=
  Sector.smul_interior hh ((Sector.dir_mem_interior_cone _).mpr
    (A.sz (C.z i)).solid.choose_spec)

structure Works (h : ℝ) : Prop where
  cert : C.Valid 1
  pos : 0 < h
  le : h ≤ C.q
  mix : ∀ i, ∀ p ∈ cuff (C.K i) 0 (1-C.δ) h, ∀ r ∈ cuff (A.sy (C.y i)) 0 C.δ h,
    p + r ∈ cuff (A.sz (C.z i)) (C.shift i h) 1 h

variable {C}

/-- Matching sums still land for small relative collar width and
small output shift, by compactness. -/
lemma Valid.works (g : C.Valid 1) : ∃ h, C.Works h := by
  refine Eventually.exists (f := 𝓝[>] 0) ?_
  have q := g.δ_pos.trans_le g.δ_le
  suffices ∀ᶠ h in 𝓝[>] 0,
      ∀ i, ∀ p ∈ cuff (C.K i) 0 (1-C.δ) h, ∀ r ∈ cuff (A.sy (C.y i)) 0 C.δ h,
        p + r ∈ cuff (A.sz (C.z i)) (C.shift i h) 1 h by
    filter_upwards [Ioc_mem_nhdsGT q,this] with h hh e
    exact ⟨g,hh.1,hh.2,e⟩
  refine eventually_all.mpr fun i => ?_
  let X := (C.K i : Set (Slope ι))
  let Y := (A.sy (C.y i) : Set (Slope ι))
  let U := interior (A.sz (C.z i)).cone
  have tube : ∀ᶠ s : ℝ × ℝ × ℝ in 𝓝 (0,1-C.δ,C.δ), ∀ w ∈ X ×ˢ Y,
      s.2.1 • dir w.1 + s.2.2 • dir w.2 - C.shift i s.1 ∈ U := by
    refine ((C.K i).compact.prod (A.sy (C.y i)).compact)
      |>.eventually_forall_of_forall_eventually fun w hw =>
        (isOpen_interior.preimage (by unfold shift; fun_prop)).mem_nhds ?_
    rw [mem_preimage]
    simp only [shift,zero_smul,sub_zero]
    rw [← dir_mix (by ring),Sector.dir_mem_interior_cone]
    exact g.mix i _ hw.1 _ hw.2
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp tube
  filter_upwards [Ioo_mem_nhdsGT hε] with h hh
  intro p hp r hr
  have a := cuff_vert hp
  have b := cuff_vert hr
  constructor
  · simp
    rw [abs_le] at a b
    constructor <;> linarith only [a,b]
  obtain ⟨x,_,u,hu,rfl⟩ := cuff_cone (Sector.zero_mem_cone _) hp
  obtain ⟨y,_,v,hv,rfl⟩ := cuff_cone (Sector.zero_mem_cone _) hr
  have d : dist (h,x,y) ((0:ℝ),1-C.δ,C.δ) < ε := by
    simp at a b
    simp only [Prod.dist_eq]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 _ _
     let qq2 := dist h 0
     let qq3 := 1 - C.δ
     let qq4 := dist x qq3
     let qq5 := max qq4 (dist y C.δ)
     let qq6 := max qq2 qq5
     let qq8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq9 := max qq2 qq5
     let qq10 := h - 0
     have qq11 := Eq.trans (RankCircuits.Cash.Rules.realDist h 0) (@RankCircuits.Cash.Proof.normAtom ℝ qq8 (|qq10|))
     let qq12 := RankCircuits.Cash.Proof.pre qq6 1 RankCircuits.Cash.Proof.eps
     have qq13 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 qq6) qq13
     let qq15 := RankCircuits.Cash.Proof.pre |qq10| 1 RankCircuits.Cash.Proof.eps
     let qq16 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq15
     let qq17 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq12
     have qq18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq11 qq14 (@RankCircuits.Cash.Proof.aj ℝ qq8 qq16 qq17)
     have qq20 := fun (qq7 : qq9 = qq2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq18 qq7
     have qq23 := fun (qq21 : qq9 = qq5) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq5 qq6 _ qq17 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq5) qq14
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq17)) qq21
     have qq24 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ qq8 qq2 qq5)
     have qq27 := @RankCircuits.Cash.Proof.azl ℝ qq8 RankCircuits.Cash.Proof.z
     have qq28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq8) qq27
     let qq29 := RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps
     let qq30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq29
     have qq31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 h) qq28 (@RankCircuits.Cash.Proof.azr ℝ qq8 qq30)
     have qq32 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq33 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 (|qq10|)) qq32
     let qq34 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq15
     have qq35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq31 qq33 (@RankCircuits.Cash.Proof.aj ℝ qq8 qq30 qq34)
     have qq37 := fun (qq26 : |qq10| = qq10) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq35 qq26
     have qq39 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq40 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq29
     have qq41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ qq31 qq39) qq33 (@RankCircuits.Cash.Proof.aj ℝ qq8 qq40 qq34)
     have qq43 := fun (qq38 : |qq10| = -qq10) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq41 qq38
     have qq44 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ qq8 qq10)
     have qq46 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq31 (And.left hh)
     have qq47 := @RankCircuits.Cash.Proof.hpos ℝ qq8 (⟨2, 0, 0⟩) rfl
     have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq8 qq29) rfl
     have qq49 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq46 qq47 qq48
     have qq50 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ qq10 qq16 qq40 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 (|qq10|))
       (RankCircuits.Cash.Proof.normNeg _ _ _ qq31 qq39) (@RankCircuits.Cash.Proof.ajs ℝ _ qq16 qq40)) (And.left qq44)
     have qq51 := @RankCircuits.Cash.Proof.aLeaf ℝ qq8 qq29 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq52 := @RankCircuits.Cash.Proof.right0 ℝ _ qq40 qq16 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq29) qq30 (RankCircuits.Cash.Proof.node qq30 qq16) qq51 (@RankCircuits.Cash.Proof.aj ℝ qq8 qq30 qq16)
     have qq53 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq49 qq50 qq52
     have qq54 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq55 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq56 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq54 qq55 qq27
     have qq58 := fun (qq45 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq40 qq34)) => have qq57 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq45 qq53 qq56 :);
       (RankCircuits.Cash.Proof.hfalse qq57 :)
     have qq59 := Or.resolve_right (Or.imp qq37 qq43 (And.right (And.right qq44))) qq58
     have qq60 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 (RankCircuits.Cash.Proof.pre ε 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq61 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 ε) qq60
     have qq62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 qq6) qq61 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq65 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ ε h _ qq40 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 ε) (@RankCircuits.Cash.Proof.normNeg ℝ _ h qq30 qq40
       (@RankCircuits.Cash.Proof.normAtom ℝ qq8 h) qq39) (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq40)) (And.right hh)
     have qq66 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 (RankCircuits.Cash.Proof.pre ε 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq67 := @RankCircuits.Cash.Proof.azr ℝ qq8 (RankCircuits.Cash.Proof.node qq40 qq16)
     have qq68 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq8 qq16 qq40) qq66 qq67
     have qq70 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq39 qq55 qq27
     let qq74 := RankCircuits.Cash.Proof.pre qq5 1 RankCircuits.Cash.Proof.eps
     let qq75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq74
     let qq76 := x - qq3
     have qq77 := And.left (@RankCircuits.Cash.Rules.abs_rule ℝ qq8 qq76)
     have qq78 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ qq8) qq27) (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq77
     have qq79 := @RankCircuits.Cash.Proof.hpos ℝ qq8 (⟨1, 0, 1⟩) rfl
     have qq80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq8 qq29) rfl
     have qq81 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq46 qq79 qq80
     have qq82 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq83 := @RankCircuits.Cash.Rules.div_rule ℝ qq8 (C.δ * h) 2
     let qq84 := RankCircuits.Cash.Proof.pre C.δ 1 RankCircuits.Cash.Proof.eps
     have qq85 := RankCircuits.Cash.Proof.preR h _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq8 qq84)
     have qq86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq85 rfl
     have qq87 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 C.δ) (@RankCircuits.Cash.Proof.normAtom ℝ qq8 h) qq86
     have qq88 := @RankCircuits.Cash.Proof.epsL ℝ qq8 RankCircuits.Cash.Proof.eps
     have qq89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq88 rfl
     have qq90 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq8 2) qq89
     let qq91 := RankCircuits.Cash.Proof.pre h 1 qq84
     have qq92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq8 qq91) rfl
     have qq93 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq87 qq90 qq92
     have qq94 := @RankCircuits.Cash.Proof.normAtom ℝ qq8 (|y - C.δ|)
     let qq95 := RankCircuits.Cash.Proof.pre |y - C.δ| 1 RankCircuits.Cash.Proof.eps
     have qq96 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq97 := @RankCircuits.Cash.Proof.ajs ℝ qq8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq91) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq95)
     have qq98 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq83 qq93) (RankCircuits.Cash.Proof.normNeg _ _ _ qq94 qq96) qq97
     have qq99 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq98 b
     let qq103 := max qq4 (dist y C.δ)
     have qq104 := Eq.trans (RankCircuits.Cash.Rules.realDist x qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq8 (|qq76|))
     have qq105 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq106 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 qq5) qq105
     let qq107 := RankCircuits.Cash.Proof.pre |qq76| 1 RankCircuits.Cash.Proof.eps
     let qq108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq107
     let qq109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq74
     have qq110 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq104 qq106 (@RankCircuits.Cash.Proof.ajs ℝ qq8 qq108 qq109)
     have qq112 := fun (qq102 : qq103 = qq4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq110 qq102
     have qq115 := fun (qq113 : qq103 = dist y C.δ) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ qq5 _ qq109 _ (@Eq.trans ℝ _ _ _
       (@RankCircuits.Cash.Rules.realDist y _) qq94) qq106 (@RankCircuits.Cash.Proof.aj ℝ _ _ qq109)) qq113
     have qq116 := @RankCircuits.Cash.Rules.max_rule ℝ qq8 qq4 (dist y C.δ)
     have qq118 := @RankCircuits.Cash.Rules.abs_rule ℝ qq8 (y - C.δ)
     have qq119 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ qq94 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq8) qq27)
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left qq118)
     have qq121 := @RankCircuits.Cash.Rules.div_rule ℝ qq8 (qq3 * h) 2
     have qq122 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq123 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq8 C.δ) qq122
     have qq124 := @RankCircuits.Cash.Proof.aj ℝ qq8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq84)
     have qq125 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq8) qq123 qq124
     have qq126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq8 qq29) rfl
     have qq127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq85 rfl
     have qq128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq126 qq127 (@RankCircuits.Cash.Proof.aj ℝ _ qq30 _)
     have qq129 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq125 (@RankCircuits.Cash.Proof.normAtom ℝ qq8 h) qq128
     have qq130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq8 qq91) rfl
     have qq131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq80 qq130 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq132 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq129 qq90 qq131
     have qq133 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq134 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq107
     have qq135 := @RankCircuits.Cash.Proof.normNeg ℝ _ (|qq76|) qq108 qq134 (@RankCircuits.Cash.Proof.normAtom ℝ qq8 (|qq76|)) qq133
     let qq136 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq91
     let qq137 := RankCircuits.Cash.Proof.node qq136 qq134
     have qq138 := @RankCircuits.Cash.Proof.aj ℝ qq8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq29) qq137
     have qq139 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq8 qq136 qq134) qq138
     have qq140 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq121 qq132) qq135 qq139
     have qq141 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq140 a
     have qq142 := @RankCircuits.Cash.Proof.aLeaf ℝ qq8 qq29 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     have qq143 := @RankCircuits.Cash.Proof.aj ℝ qq8 qq137 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre ε 1 RankCircuits.Cash.Proof.eps))
     have qq144 := @RankCircuits.Cash.Proof.aj ℝ qq8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq29) (RankCircuits.Cash.Proof.node qq137 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre ε 1 RankCircuits.Cash.Proof.eps)))
     have qq145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq142 qq143 qq144
     have qq146 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq141 qq65 qq145
     have qq148 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq91 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq149 := @RankCircuits.Cash.Proof.right0 ℝ _ qq136 qq134 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq91) RankCircuits.Cash.Proof.z qq134 qq148 (@RankCircuits.Cash.Proof.azl ℝ qq8 qq134)
     have qq150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq149 qq66 (@RankCircuits.Cash.Proof.azr ℝ qq8 qq134)
     have qq151 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq150 (@RankCircuits.Cash.Proof.aj ℝ qq8 qq75 qq134)
     have qq152 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq29 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have qq153 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq154 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq153 qq13 qq27
     have qq155 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq152 qq154 qq27
     have qq156 := @RankCircuits.Cash.Proof.azl ℝ qq8 (RankCircuits.Cash.Proof.node qq75 qq134)
     have qq157 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq155 qq151 qq156
     have qq159 := @RankCircuits.Cash.Proof.cLeaf ℝ qq8 qq74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq160 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq159 qq133 qq27
     have qq170 := fun (qq1 : ¬qq6 < ε) => have qq63 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq62 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :); have qq72 := (fun
       (qq25 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq16 qq17)) => have qq64 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq25 qq63 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ qq16 _
       (@RankCircuits.Cash.Proof.left1 ℝ _ qq16 qq17 _ _ qq16 (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq12 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ qq16)) (@RankCircuits.Cash.Proof.aj ℝ _ qq16 _)) :);
       have qq69 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq64 qq65 qq68 :); have qq71 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq59 qq69 qq70 :);
       (RankCircuits.Cash.Proof.hfalse qq71 :) :); have qq100 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq99 qq63 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have qq101 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq81 qq100 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have qq168 := (fun (qq73 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq17 qq75)) =>
       have qq120 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq73 qq119 (@RankCircuits.Cash.Proof.left0 ℝ _ qq17 qq75 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq17 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq75)) :);
       have qq147 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq120 qq146 (@RankCircuits.Cash.Proof.both ℝ _ _ qq75 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ qq75 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have qq158 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq101 qq147 qq157 :);
       have qq162 := (fun (qq117 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq109 qq108)) =>
       have qq161 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq117 qq158 qq160 :); (RankCircuits.Cash.Proof.hfalse qq161 :) :); have qq163 := (Or.resolve_left (Or.imp qq112 qq115 (And.right
       (And.right qq116))) qq162 :); have qq164 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq73 qq163 (@RankCircuits.Cash.Proof.both ℝ _ qq17 qq75 _ qq109 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq17 _) qq105
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have qq165 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ qq164 qq146 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have qq166 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq101 qq165
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ qq134 qq134 qq155 qq150 (@RankCircuits.Cash.Proof.azl ℝ qq8 qq134)) :); have qq167 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq78 qq166 qq133 :);
       (RankCircuits.Cash.Proof.hfalse qq167 :) :); (Or.elim (Or.imp qq20 qq23 (And.right qq24)) qq72 qq168 :)
     exact Classical.byContradiction qq170)
  rw [mem_ofPred_eq]
  exact interior_subset (H d (u,v) ⟨hu,hv⟩)

end Hop.Cert
end OAI.NumberTheory.EllipticRank.Apex
