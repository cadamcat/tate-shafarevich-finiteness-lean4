-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Cast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

variable {σ : Design p} {b : Batch p}
  {i i' : f.Columns} {r r' : f.Rows} {j j' : f.Patch} {u : f.r.YID}
  {x x' z z' : Slot p} {y y' : Label p}

theorem tiles_west (h : x ∈ f.tilesX σ b i j) : f.west σ b x := by
  obtain ⟨o,s,d,a,k⟩ := h
  have e : f.pass x.node.tape = j.1.1 := congrArg Prod.fst a
  refine ⟨o,⟨s, d.trans_lt i.isLt⟩,j.2,?_⟩
  rw [e]; exact k

theorem tiles_east (h : z ∈ f.tilesZ σ b r j) : f.east σ b z := by
  obtain ⟨o,s,d,-,k⟩ := h
  exact ⟨o,⟨s,d.trans_lt r.isLt⟩, f.r.keepZ_iff.mpr ⟨j.2,k⟩⟩

theorem west_tiles (h : f.west σ b x) : ∃ i j, x ∈ f.tilesX σ b i j := by
  obtain ⟨o,⟨s,d⟩,j,k⟩ := h
  exact ⟨⟨_,d⟩,(f.strand x.node,j),o,s,rfl,rfl,k⟩

theorem interchange_x (h : x ∈ f.tilesX σ b i j) (h' : x' ∈ f.tilesX σ b i j)
    (e : f.Passes σ b x y z) : f.Passes σ b x' y z := by
  obtain ⟨v,p,d,t⟩ := e.address
  exact ⟨f.tiles_west h', e.right,
    h'.2.2.2.1.trans (h.2.2.2.1.symm.trans e.shared),
    v,p,h'.2.2.1.trans (h.2.2.1.symm.trans d),t⟩

theorem interchange_z (h : z ∈ f.tilesZ σ b r j) (h' : z' ∈ f.tilesZ σ b r j)
    (e : f.Passes σ b x y z) : f.Passes σ b x y z' := by
  obtain ⟨v,p,d,t⟩ := e.address
  exact ⟨e.left,f.tiles_east h',
    e.shared.trans (h.2.2.2.1.trans h'.2.2.2.1.symm),
    v,p,d,h'.2.2.1.trans (h.2.2.1.symm.trans t)⟩

theorem interchange_y (h : y ∈ f.tilesY b r i u) (h' : y' ∈ f.tilesY b r i u)
    (e : f.Passes σ b x y z) : f.Passes σ b x y' z := by
  obtain ⟨d,rfl⟩ := h
  obtain ⟨d',rfl⟩ := h'
  obtain ⟨v,p,vx,vz⟩ := e.address
  cases f.fuel_inj b p
  exact ⟨e.left,e.right,e.shared,_,rfl,vx,vz⟩

theorem match_tile (hx : x ∈ f.tilesX σ b i j) (hy : y ∈ f.tilesY b r i u)
    (hz : z ∈ f.tilesZ σ b r j) : f.Passes σ b x y z := by
  obtain ⟨d,rfl⟩ := hy
  exact ⟨f.tiles_west hx,f.tiles_east hz,hx.2.2.2.1.trans hz.2.2.2.1.symm,_,rfl,
    hx.2.2.1,hz.2.2.1⟩

/-- Contributing groups force same strand and consistent columns and rows. -/
theorem compatibility (h : (f.lamp σ b).Touches (f.beam σ b) i j r i' u r' j') :
    i = i' ∧ r = r' ∧ j.1 = j'.1 := by
  obtain ⟨x,hx,y,⟨d,rfl⟩,z,hz,e⟩ := h
  obtain ⟨v,p,vx,vz⟩ := e.address
  cases f.fuel_inj b p
  exact ⟨Fin.ext (hx.2.2.1.symm.trans vx), Fin.ext (vz.symm.trans hz.2.2.1),
    hx.2.2.2.1.symm.trans (e.shared.trans hz.2.2.2.1)⟩

/-- Thus can apply a score argument within a strand; panel selection. -/
theorem select
    (h : (f.lamp σ b).Touches (f.beam σ b) i j r i' u r' j')
    (a d)
    (ha : (((f.lamp σ b).rx j).core p.e.margin).Mem a)
    (hd : (((f.lamp σ b).ry u).core p.e.margin).Mem d)
    (hz : (((f.lamp σ b).rz j').core p.e.margin).Mem (a+d))
    (le : (f.lamp σ b).fx j a + (f.lamp σ b).fy u d ≤ (f.lamp σ b).fz j' (a+d)) :
    i = i' ∧ r = r' ∧ j = j' ∧ f.tile j = u := by
  obtain ⟨e1,e2,st⟩ := f.compatibility h
  refine ⟨e1,e2,?_⟩
  have z : Inside f.r.row (f.r.cz σ j'.2) (f.normZ b.1.1 (a+d)) := by
    intro m
    apply (f.core_z σ b hz m).trans
    gcongr
    exact mul_le_of_le_one_left (by (set_option backward.isDefEq.respectTransparency false in
                                     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     let q4 := RankCircuits.Cash.Proof.pre (Rise.h (Step.r f)) 1 RankCircuits.Cash.Proof.eps
                                     let q5 := RankCircuits.Cash.Proof.pre (Stage.band p) 1 q4
                                     let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                     have q7 := RankCircuits.Cash.Proof.preL (Stage.band p) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q4)
                                     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                     let q10 := RankCircuits.Cash.Proof.pre (Stage.band p) 1 RankCircuits.Cash.Proof.eps
                                     let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                     have q12 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q11
                                     have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                     have q14 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.azl ℝ q3 q11)
                                     have q15 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                                     have q16 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q16 rfl
                                     have q18 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                     have q19 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q15 q17 (RankCircuits.Cash.L.packD _ _ q18)
                                     have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q22 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                     have q23 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q21 q22
                                     have q24 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                                     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q26 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q25 q22
                                     have q27 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Stage.band p)
                                     have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q16 rfl
                                     have q30 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q29
                                     have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q30 q17
                                     have q32 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 2) q31
                                     have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                     have q34 := @RankCircuits.Cash.Proof.ajs ℝ q3 q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
                                     have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q27 (RankCircuits.Cash.Proof.normNeg _ _ _ q32 q33) q34
                                     have q36 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q35 (And.left (Stage.band_rule p))
                                     have q37 := RankCircuits.Cash.L.negD _ _ 5 q26 (RankCircuits.Cash.L.packD _ _ q36)
                                     have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q10) rfl
                                     have q40 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q10)
                                     have q41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q38 q39 q40
                                     have q42 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q24 q41 q37
                                     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q16 rfl
                                     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q10) rfl
                                     have q45 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q11
                                     have q46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q45
                                     have q47 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q15 q46 (RankCircuits.Cash.L.negD _ _ _ q23 q42)
                                     have q48 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                                     have q49 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q51 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q48 q49 q15 q24 q38 q50
                                     have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q11) 1 RankCircuits.Cash.Proof.eps)
                                     have q54 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q52 (@RankCircuits.Cash.Proof.azr ℝ q3 q53)
                                     have q55 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q53 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                     have q57 := fun (q9 : RankCircuits.Cash.L.D q11 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q12 q51 q14 q54 _ _ _ _ q9 q19 q47 q55 (@Eq.refl Bool true)
                                     have q59 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                       (RankCircuits.Cash.Proof.normNeg _ _ _ q32 q33) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (And.left (@h_rule p (Step.r f)))
                                     have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q61 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q60 q22
                                     have q62 := RankCircuits.Cash.L.negD _ _ 5 q61 (RankCircuits.Cash.L.packD _ _ q59)
                                     have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q4) rfl
                                     have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q38 q63 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q65 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q24 q64 q62
                                     have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q67 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q66 q22
                                     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q4) rfl
                                     have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q68 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q70 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q15 q69 (RankCircuits.Cash.L.negD _ _ _ q67 q65)
                                     have q72 := fun (q58 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q51
                                       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q52 (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q58 q19 q70
                                       (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                     have q74 := fun (q2 : RankCircuits.Cash.L.D q6 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q57) (RankCircuits.Cash.L.refute _ _ q72) q2 rfl
                                     let q76 := RankCircuits.Cash.Proof.pre (zone (Step.r f)) 1 RankCircuits.Cash.Proof.eps
                                     let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                     let q79 : ℝ := Nat.cast (Stage.K p)
                                     let q80 := q79⁻¹
                                     let q81 := RankCircuits.Cash.Proof.pre q80 1 RankCircuits.Cash.Proof.eps
                                     have q82 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q3 q79)
                                     have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q89 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q79) q88
                                     have q90 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps))
                                     have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q89 q90
                                     have q93 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (Stage.K p)
                                     have q94 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q79 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q79)
                                       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q22) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q93
                                     have q95 := RankCircuits.Cash.L.negD _ _ 5 q88 (RankCircuits.Cash.L.packD _ _ q94)
                                     have q97 := fun (q87 : q79 < 0) => have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q91 q87 :); have q96 := (RankCircuits.Cash.L.intersect _ 1 6
                                       (RankCircuits.Cash.L.packD _ _ q92) q95 :); (RankCircuits.Cash.L.botD _ q96 :)
                                     have q98 := fun (q78 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) 2) => have q86 := (fun (q83 : 0 ≤ q80) =>
                                       have q84 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q80 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q80)
                                       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q22) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q83 :); have q85 := (RankCircuits.Cash.L.intersect _ 5 _
                                       (RankCircuits.Cash.L.packD _ _ q84) q78 :); (RankCircuits.Cash.L.botD _ q85 :) :); (Or.elim q82 q86 q97 :)
                                     let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (zone (Step.r f)) 1 q81)
                                     have q101 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q100
                                     let q102 := RankCircuits.Cash.Proof.pre (row (Step.r f)) 1 RankCircuits.Cash.Proof.eps
                                     have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q104 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (row (Step.r f))
                                     have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q106 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102)
                                     have q107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q104 q105) q106
                                     have q110 := @RankCircuits.Cash.Rules.div_rule ℝ q3 (zone (Step.r f)) q79
                                     have q111 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (zone (Step.r f))
                                     have q112 := RankCircuits.Cash.Proof.preL (zone (Step.r f)) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q81)
                                     have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
                                     have q114 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q111 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q80) q113
                                     have q115 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q110 q114) (RankCircuits.Cash.Proof.normNeg _ _ _ q104 q105) (@RankCircuits.Cash.Proof.aj ℝ _ q100 _)
                                     have q116 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q115 (@Rise.row_eq p (Step.r f))
                                     have q117 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                                     have q118 := @RankCircuits.Cash.Proof.left1 ℝ _ q100 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102) RankCircuits.Cash.Proof.z q100 q103
                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q100)
                                     let q119 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102)) 1 RankCircuits.Cash.Proof.eps
                                     have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q121 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q100) 1 RankCircuits.Cash.Proof.eps)
                                     have q122 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.azr ℝ q3 q121)
                                     have q123 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q121 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q119))
                                     have q128 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Rise.h (Step.r f))
                                     have q129 := @RankCircuits.Cash.Proof.normMul ℝ _ (Stage.band p) (Rise.h (Step.r f)) q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4) q6 q27 q128 q8
                                     have q130 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q131 := @RankCircuits.Cash.Proof.ajs ℝ q3 q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
                                     have q132 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q129 (RankCircuits.Cash.Proof.normNeg _ _ _ q111 q130) q131
                                     have q133 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q132 (@zone_eq p (Step.r f))
                                     have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q136 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q6 q77 (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q5) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q134 q135 q22
                                     have q137 := RankCircuits.Cash.L.negD _ _ 4 q136 (RankCircuits.Cash.L.packD _ _ q133)
                                     have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q139 := @RankCircuits.Cash.Proof.both ℝ _ q77 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q76) q6 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q130 q138 q22
                                     have q140 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q6
                                     have q141 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q77
                                     have q142 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q6 q77 RankCircuits.Cash.Proof.z q6 q134 (@RankCircuits.Cash.Proof.azl ℝ q3 q6)
                                     let q143 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q77) 1 RankCircuits.Cash.Proof.eps
                                     have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q143 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q145 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                                     have q146 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145)
                                     have q147 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q144 q146
                                     have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q150 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q143) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q143)
                                       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q148 q149 q22
                                     have q151 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q143) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145))
                                     have q153 := fun (q1 : ¬0 ≤ row (Step.r f)) => have q108 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q107 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                       have q109 := (RankCircuits.Cash.L.negD _ _ 1 q103 (RankCircuits.Cash.L.packD _ _ q108) :); have q125 := (fun (q99 : RankCircuits.Cash.L.D q100 5) =>
                                       RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q101 q117 q118 q122 _ 2 4 _ q99 q109 (RankCircuits.Cash.L.packD _ _ q116) q123 (@Eq.refl Bool true) :); have q127 := (fun
                                       (q75 : RankCircuits.Cash.L.D q77 5) => RankCircuits.Cash.L.Product.conflict _ _ _ q113 _ _ _ q75 (RankCircuits.Cash.L.refute _ _ q98) (RankCircuits.Cash.L.refute _ _ q125) (@Eq.refl Bool true) :);
                                       (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q140 q141 q142 q147 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q74) (RankCircuits.Cash.L.refute _ _ q127) (RankCircuits.Cash.L.negD _ _ 4 q139 q137)
                                          (RankCircuits.Cash.L.negD _ _ _ q150 q151) (@Eq.refl Bool true) :)
                                     exact Classical.byContradiction q153)) (sub_le_self _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                let q4 := (Stage.e p).s
                                                                                                have q5 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                                                have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 50 50 q5) rfl
                                                                                                have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 25 25 q5) rfl
                                                                                                have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 24 1 q5) rfl
                                                                                                have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 12 12 q5) rfl
                                                                                                have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 6 q5) rfl
                                                                                                have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q5) rfl
                                                                                                have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q5) rfl
                                                                                                have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q5) rfl
                                                                                                have q21 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _
                                                                                                  (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                                                                                                  (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                                                                                                have q23 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 1 1 _
                                                                                                  (RankCircuits.Cash.L.packD _ _ q21) (RankCircuits.Cash.L.packD _ _ q21) q19 rfl
                                                                                                have q25 := fun (q17 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ 1 _
                                                                                                  (RankCircuits.Cash.L.refute _ _ q23) (RankCircuits.Cash.L.packD _ _ q21) q17 rfl
                                                                                                have q27 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _
                                                                                                  (RankCircuits.Cash.L.refute _ _ q25) (RankCircuits.Cash.L.refute _ _ q25) q15 rfl
                                                                                                have q29 := fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _
                                                                                                  (RankCircuits.Cash.L.refute _ _ q27) (RankCircuits.Cash.L.refute _ _ q27) q13 rfl
                                                                                                have q31 := fun (q11 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q12 _ _ _
                                                                                                  (RankCircuits.Cash.L.refute _ _ q29) (RankCircuits.Cash.L.refute _ _ q29) q11 rfl
                                                                                                have q33 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 25 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q10 _ 1 _
                                                                                                  (RankCircuits.Cash.L.refute _ _ q31) (RankCircuits.Cash.L.packD _ _ q21) q9 rfl
                                                                                                have q35 := fun (q7 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 50 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _
                                                                                                  (RankCircuits.Cash.L.refute _ _ q33) (RankCircuits.Cash.L.refute _ _ q33) q7 rfl
                                                                                                have q37 := fun (q2 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 100 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q6 _ _ _
                                                                                                  (RankCircuits.Cash.L.refute _ _ q35) (RankCircuits.Cash.L.refute _ _ q35) q2 rfl
                                                                                                have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Env.margin (Stage.e p)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                                                                                                  (⟨1, 0, 0⟩) rfl
                                                                                                have q39 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Env.margin (Stage.e p))
                                                                                                have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Env.margin (Stage.e p)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                                  (⟨0, 1, 0⟩) rfl
                                                                                                have q41 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Env.margin
                                                                                                  (Stage.e p)) 1 RankCircuits.Cash.Proof.eps))
                                                                                                have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3)
                                                                                                  (RankCircuits.Cash.Proof.normNeg _ _ _ q39 q40) q41
                                                                                                have q45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 1 _ _
                                                                                                  (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q20) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q18
                                                                                                have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q16
                                                                                                have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q14
                                                                                                have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q12
                                                                                                have q49 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q10
                                                                                                have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q49 q8) q6
                                                                                                have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q50 (RankCircuits.Cash.Proof.normNeg _ _ _ q39 q40) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                have q52 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q51 (Stage.margin_rule p)
                                                                                                have q53 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 100 RankCircuits.Cash.Proof.eps))
                                                                                                have q54 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre (Env.margin (Stage.e p)) 1 RankCircuits.Cash.Proof.eps))
                                                                                                have q55 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 100 RankCircuits.Cash.Proof.eps))
                                                                                                have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre (Env.margin (Stage.e p)) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                                                                                                  (⟨1, 0, 0⟩) rfl
                                                                                                have q57 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                                  (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 100 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))
                                                                                                have q58 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                  (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre q4 100 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                  (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Env.margin
                                                                                                  (Stage.e p)) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)))
                                                                                                have q60 := fun (q1 : ¬0 ≤ Env.margin (Stage.e p)) => have q43 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q42
                                                                                                  (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q44 := (RankCircuits.Cash.L.negD _ _ 1 q38 (RankCircuits.Cash.L.packD _ _ q43) :);
                                                                                                  (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q53 q54 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q38 q55)
                                                                                                     (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q56 q57) _ 2 4 _ (RankCircuits.Cash.L.refute _ _ q37) q44 (RankCircuits.Cash.L.packD _ _ q52) q58
                                                                                                     (@Eq.refl Bool true) :)
                                                                                                exact Classical.byContradiction q60)))
  dsimp only [lamp] at le
  rw [←st] at le
  obtain ⟨pair,tile⟩ := f.r.select (f.core_x σ b ha) (f.core_y σ b hd) z (f.norm_sum ..)
    (by linarith only [le])
  exact ⟨Prod.ext st pair,tile⟩

theorem score_add (σ b) (j : f.Patch) (a d) :
    (f.lamp σ b).fx j a + (f.lamp σ b).fy (f.tile j) d = (f.lamp σ b).fz j (a+d) := by
  dsimp only [lamp,tile]
  rw [f.norm_sum _ a d, f.r.xScore_add]
  abel

end Step
end OAI.NumberTheory.EllipticRank.Geo
