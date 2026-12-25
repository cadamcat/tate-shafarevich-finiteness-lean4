-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Inventory
public import OAI.NumberTheory.EllipticRank.Housing.Weight
public import OAI.NumberTheory.EllipticRank.Housing.Activate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Finset

namespace Slot

private theorem payload_formula {d} (z w : ℝ) (t : Tags) (c : Point d) :
    (Cell.payload ⟨z,t,⟨c,fun _ => w⟩⟩) = w^d / z^(d+8) := by
  simp [Cell.payload,Rect.vol]

private theorem scale (j : Layer p) {w z : ℝ} (t : Tags) (c : Point p.e.d)
    {w' z'} (hw : w = j.lift * w') (hz : z = j.lift * z') :
    j.echo * (Cell.payload ⟨z,t,⟨c,fun _ => w⟩⟩) = w'^p.e.d / z'^(p.e.d+8) := by
  have nz : j.lift ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                              let q3 := RankCircuits.Cash.Proof.pre (Layer.lift j) 1 RankCircuits.Cash.Proof.eps
                              have q4 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                              have q5 := @RankCircuits.Cash.L.linkOne ℝ q2 RankCircuits.Cash.L.Rules.realLaw
                              have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q7 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                              have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Layer.lift j)
                              have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q11 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                              have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q10) q11
                              have q15 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                              have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q17 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                              have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q16 q8 q17
                              have q19 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q6 q10 q17
                              have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                (@RankCircuits.Cash.Proof.normOne ℝ _) q16) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (And.left (@Layer.lift_rule p j))
                              have q21 := RankCircuits.Cash.L.negD _ _ 5 q19 (RankCircuits.Cash.L.packD _ _ q20)
                              have q23 := fun (q1 : ¬Layer.lift j ≠ 0) => have q13 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q12 (Classical.byContradiction q1) :);
                                have q14 := (RankCircuits.Cash.L.negD _ _ 4 q8 (RankCircuits.Cash.L.packD _ _ q13) :);
                                (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q4 q5 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q6 q7) (@RankCircuits.Cash.Proof.azr ℝ _ _) 4 1 5 _ q14 (RankCircuits.Cash.L.packD _ _ q15)
                                   (RankCircuits.Cash.L.negD _ _ 6 q18 q21) (@RankCircuits.Cash.L.topD ℝ _ _) rfl :)
                              exact Classical.byContradiction q23)
  rw [payload_formula,hw,hz,j.echo_eq,mul_pow,mul_pow,pow_add]
  field_simp

private def hubLoad (p : Stage) := (p.dust*p.mesh)^p.e.d / p.e.zmin^(p.e.d+8)
private def slotLoad (x : Node p) :=
  (p.dust*x.s.B/x.s.gridN)^p.e.d / (p.e.zmin*x.s.P)^(p.e.d+8)

private theorem hub_scale (j : Layer p) :
    j.echo * j.booth.payload = hubLoad p :=
  scale j _ _ (by rw [Layer.width,Layer.W,mul_assoc]) rfl

private theorem slot_scale (j : Layer p) (x : Node p) :
    j.echo * (x.s.booth j x.grid).payload = slotLoad x :=
  scale j _ _ (by rw [Shape.width, Shape.total, Layer.W, mul_assoc,mul_div_assoc])
    (by rw [Shape.level,Layer.Q,mul_assoc])

private def quota (p : Stage) :=
  (∑ _ : Share p, hubLoad p) +
    ∑ _ : Fin p.copies, ∑ x : Node p, slotLoad x

/-- Equal nominal total mass per layer. -/
private theorem sum_layers (g : Layer p → ℝ) :
    (∑ x : Slot p, g x.layer * x.booth.payload) = ∑ j, g j * quota p := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma]
  conv_lhs =>
    rhs
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [quota,mul_add]
  congr 1
  · change (∑ _ : Fin j.echo, ∑ _ : Share p, g j * j.booth.payload) = _
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,hub_scale]
  · change (∑ _ : Fin j.echo, ∑ _ : Fin p.copies, ∑ x : Node p,
      g j * (x.s.booth j x.grid).payload) = _
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,slot_scale]

private theorem full :
    p.stock.weight Set.univ = p.height * quota p := by
  rw [Stock.weight_univ]
  change (∑ᶠ x : Slot p, x.booth.payload) = _
  rw [finsum_eq_sum_of_fintype]
  simpa [Layer] using sum_layers (p:=p) (fun _ => 1)

private def last (p : Stage) : Layer p :=
  ⟨p.height-1,by have := NeZero.pos p.height; omega⟩

private theorem last_open (j : Layer p) : j.Open ↔ j ≠ last p := by
  simp only [Layer.Open,last,Ne,Fin.ext_iff]
  omega

private theorem base : p.stock.weight {x : Slot p | x.layer.Open} =
    (p.height - 1 : ℝ) * quota p := by
  let g (j : Layer p) := 1 - (if j = last p then (1:ℝ) else 0)
  change (∑ᶠ x : Slot p, _) = _
  rw [finsum_eq_sum_of_fintype]
  apply Eq.trans (b := ∑ x : Slot p, g x.layer * x.booth.payload)
  · refine sum_congr rfl fun x _ => ?_
    simp only [Set.indicator,Set.mem_ofPred,last_open,stock_place,g]
    split_ifs <;> simp_all
  rw [sum_layers, ← sum_mul]
  simp [g,sum_sub_distrib, Layer]

set_option maxHeartbeats 4000000 in
/-- `Ready` if packed and covering inputs on all non-final layers. -/
theorem bridge_ready {P : Piece p.stock} (pack : P.Packed p.e)
    (inc : ∀ x : Slot p, x.layer.Open → x ∈ P.xs) :
    Ready p.e p.stock p.L⁻¹ P.table := by
  apply pack.ready p.valid p.fits (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := p.L⁻¹
                                       let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       let q5 : ℝ := Nat.cast (Stage.A p)
                                       let q6 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                       let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                       let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                       let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                       have q10 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q7
                                       have q11 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                       have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q4 q7)
                                       have q14 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                       have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q17
                                       have q19 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                       have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q18 q19
                                       let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                       have q24 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q23
                                       have q26 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                       have q27 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q26
                                       have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                       have q30 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q26
                                       have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                       have q33 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q26
                                       have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                       have q36 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q26
                                       have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                       have q39 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q26
                                       have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                       have q42 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q26
                                       have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                       have q45 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q26
                                       have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                       have q48 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q26
                                       have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                       have q51 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q26
                                       have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                       have q54 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q26
                                       have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                       have q57 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q26
                                       have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                       have q60 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q26
                                       have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                       have q63 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q26
                                       have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                       let q66 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
                                       have q67 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q66
                                       let q69 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                       let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                                       have q71 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q70
                                       have q72 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q73 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl
                                       have q74 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                       have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q26 rfl
                                       have q76 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                       have q77 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                       have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q26 rfl
                                       have q79 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                       have q80 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q72 q72 q74 q74 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q26 rfl)
                                         (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q72 q72 q74 q74 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q26 rfl)
                                         (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q77 q77 q78 q79
                                       have q81 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q80 q72 q73 q74 q75 q76
                                       have q82 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl
                                       have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q26 rfl
                                       have q84 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                       have q85 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q81 q81 q82 q82 q83 q84
                                       have q86 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1024, 0, 0⟩) rfl
                                       have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q26 rfl
                                       have q88 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                       have q89 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q85 q85 q86 q86 q87 q88
                                       have q90 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1048576, 0, 0⟩) rfl
                                       have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q26 rfl
                                       have q92 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                       have q93 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q89 q89 q90 q90 q91 q92
                                       have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                       have q95 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q94 (@RankCircuits.Cash.Proof.azl ℝ q4 q70)
                                       have q96 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1099511627776, 0, 0⟩) rfl
                                       have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q26 rfl
                                       have q98 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q96 q97 (RankCircuits.Cash.L.packD _ _ q14)
                                       have q99 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1099511627775⟩) rfl
                                       have q100 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast p.n)
                                       have q101 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2)
                                       have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q26 rfl
                                       have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q101 q102
                                       have q104 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q103 q78
                                       have q105 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q104 (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q75
                                       have q106 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q105 q83
                                       have q107 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q106 q87
                                       have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q107 q91
                                       have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                       have q110 := @RankCircuits.Cash.Proof.ajs ℝ q4 q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q111 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q100 (RankCircuits.Cash.Proof.normNeg _ _ _ q108 q109) q110
                                       have q112 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q111 (Stage.lower p)
                                       have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q114 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                       have q115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q94 q113 q114
                                       have q116 := RankCircuits.Cash.L.negD _ _ 5 q115 (RankCircuits.Cash.L.packD _ _ q112)
                                       have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q26 rfl
                                       have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q69) rfl
                                       have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q120 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q99 q119 q116
                                       have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q69 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                       have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q122 q114
                                       have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q26 rfl
                                       have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q69) rfl
                                       have q126 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q70
                                       have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126
                                       have q128 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q96 q127 (RankCircuits.Cash.L.negD _ _ _ q123 q120)
                                       have q129 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨40, 0, 0⟩) rfl
                                       have q130 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q130 rfl
                                       let q132 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
                                       have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q132) (@Eq.refl Bool true)
                                       let q134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q132
                                       have q135 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q134
                                       have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q133 q135
                                       have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q132 (⟨0, 1, 39⟩) (⟨1, 0, 39⟩) rfl
                                       have q139 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q132) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                         (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 39⟩ q132) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q137 q138 q114
                                       have q140 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q132))
                                       have q141 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q129 q136 (RankCircuits.Cash.L.negD _ _ _ q139 q140)
                                       have q143 := fun (q68 : RankCircuits.Cash.L.D q70 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q71 q93 q95 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q68 q98 q128 q141 rfl
                                       have q144 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Stage.N p)
                                       have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q146 := @RankCircuits.Cash.Proof.aj ℝ q4 q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
                                       have q147 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q100 (RankCircuits.Cash.Proof.normNeg _ _ _ q144 q145) q146
                                       have q148 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q147 (Stage.cast_N p)
                                       have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q150 := @RankCircuits.Cash.Proof.left1 ℝ _ q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                         (Stage.N p) 1 RankCircuits.Cash.Proof.eps)) q66 RankCircuits.Cash.Proof.z q70 q149 (@RankCircuits.Cash.Proof.azr ℝ q4 q70)
                                       let q151 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q66) 1 RankCircuits.Cash.Proof.eps
                                       have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q153 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.azl ℝ q4 q134)
                                       have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q132 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q156 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q151) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q132) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q151) q134 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q154 q155 q114
                                       have q157 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q151) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q132))
                                       have q159 := fun (q65 : RankCircuits.Cash.L.D q66 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q71 q67 q150 q153 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q143) q65
                                         (RankCircuits.Cash.L.packD _ _ q148) (RankCircuits.Cash.L.negD _ _ _ q156 q157) (@Eq.refl Bool true)
                                       have q161 := fun (q62 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ _ _ (RankCircuits.Cash.L.refute _ _ q159) (RankCircuits.Cash.L.refute _ _ q159) q62 rfl
                                       have q163 := fun (q59 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ _ _ (RankCircuits.Cash.L.refute _ _ q161) (RankCircuits.Cash.L.refute _ _ q159) q59 rfl
                                       have q165 := fun (q56 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _ (RankCircuits.Cash.L.refute _ _ q163) (RankCircuits.Cash.L.refute _ _ q163) q56 rfl
                                       have q167 := fun (q53 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _ (RankCircuits.Cash.L.refute _ _ q165) (RankCircuits.Cash.L.refute _ _ q159) q53 rfl
                                       have q169 := fun (q50 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ _ _ (RankCircuits.Cash.L.refute _ _ q167) (RankCircuits.Cash.L.refute _ _ q167) q50 rfl
                                       have q171 := fun (q47 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q169) (RankCircuits.Cash.L.refute _ _ q159) q47 rfl
                                       have q173 := fun (q44 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q46 _ _ _ (RankCircuits.Cash.L.refute _ _ q171) (RankCircuits.Cash.L.refute _ _ q171) q44 rfl
                                       have q175 := fun (q41 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q43 _ _ _ (RankCircuits.Cash.L.refute _ _ q173) (RankCircuits.Cash.L.refute _ _ q159) q41 rfl
                                       have q177 := fun (q38 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ _ _ (RankCircuits.Cash.L.refute _ _ q175) (RankCircuits.Cash.L.refute _ _ q175) q38 rfl
                                       have q179 := fun (q35 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q177) (RankCircuits.Cash.L.refute _ _ q177) q35 rfl
                                       have q181 := fun (q32 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q179) (RankCircuits.Cash.L.refute _ _ q159) q32 rfl
                                       have q183 := fun (q29 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q181) (RankCircuits.Cash.L.refute _ _ q181) q29 rfl
                                       have q185 := fun (q25 : RankCircuits.Cash.L.D q23 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q183) (RankCircuits.Cash.L.refute _ _ q183) q25 rfl
                                       have q186 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q144) q64
                                       have q187 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q186 q144 q61
                                       have q188 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q187 q58
                                       have q189 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q188 q144 q55
                                       have q190 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q189 q52
                                       have q191 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q190 q144 q49
                                       have q192 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q191 q46
                                       have q193 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q192 q144 q43
                                       have q194 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q193 q40
                                       have q195 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q194 q37
                                       have q196 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q195 q144 q34
                                       have q197 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q196 q31
                                       have q198 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q197 q28
                                       have q199 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q198 q18 (@RankCircuits.Cash.Proof.aj ℝ _ q23 _)
                                       have q200 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q199 (Stage.cast_A p)
                                       have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q202 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.azr ℝ q4 q23)
                                       have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q23) 1 RankCircuits.Cash.Proof.eps)
                                       have q205 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q203 (@RankCircuits.Cash.Proof.azr ℝ q4 q204)
                                       let q206 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                       have q207 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.node q204 q206)
                                       have q209 := fun (q22 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q24 q10 q202 q205 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q185) q22
                                         (RankCircuits.Cash.L.packD _ _ q200) q207 (@Eq.refl Bool true)
                                       have q210 := @RankCircuits.Cash.L.weaken ℝ _ q7 1 3 rfl (RankCircuits.Cash.L.refute _ _ q209)
                                       have q212 := fun (q16 : q5 = 0) => have q21 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q20 q16 :); have q211 := (RankCircuits.Cash.L.intersect _ 4 3
                                         (RankCircuits.Cash.L.packD _ _ q21) (RankCircuits.Cash.L.negD _ _ _ q17 q210) :); (RankCircuits.Cash.L.botD _ q211 :)
                                       have q218 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) 1) =>
                                         have q216 := (fun (q213 : 1 ≤ q5) => have q214 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ q7 _ _
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) q121) (@RankCircuits.Cash.Proof.ajs ℝ _ q7 _)) q213 :);
                                         have q215 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q214) (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q7 _ _ _ q121 q201 q114) q15) :);
                                         (RankCircuits.Cash.L.botD _ q215 :) :); (Or.elim (RankCircuits.Cash.L.Rules.natGap (Stage.A p)) q212 q216 :)
                                       have q219 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q201 q114
                                       have q220 := RankCircuits.Cash.L.negD _ _ _ q219 (RankCircuits.Cash.L.refute _ _ q218)
                                       have q222 := fun (q3 : RankCircuits.Cash.L.D q9 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13 (@RankCircuits.Cash.Proof.azr ℝ q4 q9) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q7)
                                         (RankCircuits.Cash.L.packD _ _ q14) q220 q3 rfl
                                       have q223 := @RankCircuits.Cash.L.unpackD ℝ q4 q9 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q222)
                                       let q224 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 48 RankCircuits.Cash.Proof.eps)
                                       have q225 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q224
                                       let q226 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 96 RankCircuits.Cash.Proof.eps)
                                       have q227 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q226
                                       have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 48 48 q26) rfl
                                       let q229 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q224) 1 RankCircuits.Cash.Proof.eps
                                       have q230 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q229 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q231 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q229 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q232 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q226) 1 RankCircuits.Cash.Proof.eps
                                       let q233 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q232
                                       have q234 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q231 (@RankCircuits.Cash.Proof.azr ℝ q4 q233)
                                       have q235 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q225 q227 q228 q230 q234
                                       have q236 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q235)
                                       have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 62499374⟩) (⟨64, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q232) (@Eq.refl Bool true)
                                       have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 62499374⟩) (⟨0, 128, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q229) (@Eq.refl Bool true)
                                       let q239 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 62499374⟩ q232
                                       let q240 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 62499374⟩ q229
                                       have q241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q237 q238 (@RankCircuits.Cash.Proof.aj ℝ q4 q239 q240)
                                       let q243 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3125 RankCircuits.Cash.Proof.eps)
                                       let q244 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q243) 1 RankCircuits.Cash.Proof.eps
                                       let q245 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244
                                       let q246 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3124 RankCircuits.Cash.Proof.eps)
                                       let q247 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q246) 1 RankCircuits.Cash.Proof.eps
                                       let q248 := RankCircuits.Cash.Proof.pre (Real.log p.L) 1 RankCircuits.Cash.Proof.eps
                                       let q249 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q245 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q247)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q248)
                                       have q250 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q246
                                       have q251 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q243
                                       have q252 := RankCircuits.Cash.Proof.preB p.L _ _ _ 3124 1 q26
                                       have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q252 rfl
                                       have q254 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log p.L)
                                       have q255 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q254
                                       let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q247
                                       let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q248
                                       have q258 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q248 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q259 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q247 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q260 := @RankCircuits.Cash.Proof.left1 ℝ _ q245 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q247) q256 RankCircuits.Cash.Proof.z q245 q259 (@RankCircuits.Cash.Proof.azr ℝ q4 q245)
                                       have q261 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q260 q258 (@RankCircuits.Cash.Proof.azr ℝ q4 q245)
                                       have q262 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q250 q255 q251 q253 (@RankCircuits.Cash.Proof.aj ℝ q4 q256 q257) q261
                                       have q264 := RankCircuits.Cash.Proof.preB p.L _ _ _ 3125 3125 q26
                                       have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q264 rfl
                                       let q267 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 6250 RankCircuits.Cash.Proof.eps)
                                       have q268 := RankCircuits.Cash.Proof.preB p.L _ _ _ 6250 6250 q26
                                       have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q268 rfl
                                       have q270 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q265)
                                       let q272 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 12500 RankCircuits.Cash.Proof.eps)
                                       have q273 := RankCircuits.Cash.Proof.preB p.L _ _ _ 12500 12500 q26
                                       have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q273 rfl
                                       have q275 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q269)
                                       let q277 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 25000 RankCircuits.Cash.Proof.eps)
                                       have q278 := RankCircuits.Cash.Proof.preB p.L _ _ _ 25000 25000 q26
                                       have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q278 rfl
                                       have q280 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q274)
                                       let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 50000 RankCircuits.Cash.Proof.eps)
                                       have q283 := RankCircuits.Cash.Proof.preB p.L _ _ _ 50000 50000 q26
                                       have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q283 rfl
                                       have q285 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q279)
                                       let q287 := p.L ^ 100000
                                       have q288 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q287)
                                       let q290 := q287⁻¹
                                       let q291 := RankCircuits.Cash.Proof.pre q290 1 RankCircuits.Cash.Proof.eps
                                       have q292 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q291 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q293 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q290) q292
                                       have q294 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q291)
                                       have q295 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q293 q294
                                       let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q291
                                       have q299 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L)
                                       have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 1 1 q26) rfl
                                       have q301 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q299 q300
                                       have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 2 1 q26) rfl
                                       have q303 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q301 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q302
                                       have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 3 3 q26) rfl
                                       have q305 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q303 q304
                                       have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 6 6 q26) rfl
                                       have q307 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q305 q306
                                       have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 12 12 q26) rfl
                                       have q309 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q307 q308
                                       have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 24 24 q26) rfl
                                       have q311 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q309 q310
                                       have q312 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q311 q228
                                       have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 96 1 q26) rfl
                                       have q314 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q312 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q313
                                       have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 97 97 q26) rfl
                                       have q316 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q314 q315
                                       have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 194 1 q26) rfl
                                       have q318 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q316 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q317
                                       have q319 := RankCircuits.Cash.Proof.preB p.L _ _ _ 195 195 q26
                                       have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q319 rfl
                                       have q321 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q318 q320
                                       have q322 := RankCircuits.Cash.Proof.preB p.L _ _ _ 390 390 q26
                                       have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q322 rfl
                                       have q324 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q321 q323
                                       have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 780 1 q26) rfl
                                       have q326 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q324 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q325
                                       have q327 := RankCircuits.Cash.Proof.preB p.L _ _ _ 781 781 q26
                                       have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 rfl
                                       have q329 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q326 q328
                                       have q330 := RankCircuits.Cash.Proof.preB p.L _ _ _ 1562 1562 q26
                                       have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q330 rfl
                                       have q332 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q329 q331
                                       have q333 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q332 (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q253
                                       have q334 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q333 q265
                                       have q335 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q334 q269
                                       have q336 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q335 q274
                                       have q337 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q336 q279
                                       have q338 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q337 q284
                                       have q339 := RankCircuits.Cash.Proof.invOther _ _ _ _ q338 q338 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q290)
                                       have q340 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q287⁻¹)
                                       have q341 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q114) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                                       have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q291) (@Eq.refl Bool true)
                                       have q343 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q290 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q298 q298 (@RankCircuits.Cash.Proof.normOne ℝ q4)
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q4 q290) q342
                                       have q344 := @Eq.trans ℝ (1 / q287) (1 * q290) q298 (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 q287) q343
                                       have q345 := @RankCircuits.Cash.Proof.normAtom ℝ q4 ((Stage.e p).s)
                                       let q346 := RankCircuits.Cash.Proof.pre (Stage.e p).s 1 RankCircuits.Cash.Proof.eps
                                       have q347 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q346 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q348 := @RankCircuits.Cash.Proof.ajs ℝ q4 q298 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q346)
                                       have q349 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q344 (RankCircuits.Cash.Proof.normNeg _ _ _ q345 q347) q348
                                       have q350 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q349 (And.right (Stage.s_rule p))
                                       have q351 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q346 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q351 q292 q114
                                       have q353 := RankCircuits.Cash.L.negD _ _ 5 q352 (RankCircuits.Cash.L.packD _ _ q350)
                                       let q354 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q346
                                       have q355 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q354
                                       have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q291 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q357 := @RankCircuits.Cash.Proof.left1 ℝ _ q354 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q291) q298 RankCircuits.Cash.Proof.z q354 q356 (@RankCircuits.Cash.Proof.azr ℝ q4 q354)
                                       let q358 := RankCircuits.Cash.Proof.pre (Real.log q287⁻¹) 1 RankCircuits.Cash.Proof.eps
                                       have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q358 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q360 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q354) 1 RankCircuits.Cash.Proof.eps
                                       let q361 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q360
                                       have q362 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q359 (@RankCircuits.Cash.Proof.azl ℝ q4 q361)
                                       have q363 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q358 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q364 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q360 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q365 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q358
                                       let q366 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q360
                                       have q367 := @RankCircuits.Cash.Proof.both ℝ _ q365 q366 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q358) q361 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q363 q364 q114
                                       let q368 := RankCircuits.Cash.Proof.node q365 q366
                                       have q369 := RankCircuits.Cash.L.negD _ _ _ q367 (@RankCircuits.Cash.L.topD ℝ q4 q368)
                                       have q371 := fun (q297 : RankCircuits.Cash.L.D q298 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q355 (RankCircuits.Cash.L.linkGiven _ _ _ q339 q340) q357 q362 1 _ 6 7
                                         (RankCircuits.Cash.L.packD _ _ q341) q297 q353 q369 (@Eq.refl Bool true)
                                       have q372 := RankCircuits.Cash.L.negD _ _ _ q292 (RankCircuits.Cash.L.refute _ _ q371)
                                       have q374 := fun (q289 : q290 ≤ 0) => have q296 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q295 q289 :); have q373 := (RankCircuits.Cash.L.intersect _ 5 2
                                         (RankCircuits.Cash.L.packD _ _ q296) q372 :); (RankCircuits.Cash.L.botD _ q373 :)
                                       have q376 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q114
                                       have q377 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 100000 RankCircuits.Cash.Proof.eps))
                                       have q378 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q338 q376 q377
                                       have q382 := fun (q286 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 100000 RankCircuits.Cash.Proof.eps)) 6) => have q381 := (fun (q375 : 0 < q287) =>
                                         have q379 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q378 q375 :); have q380 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q379) q286 :);
                                         (RankCircuits.Cash.L.botD _ q380 :) :); (Or.elim (And.left q288) q374 q381 :)
                                       have q384 := fun (q281 : RankCircuits.Cash.L.D q282 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q284 _ 5 _ q281 q285 (RankCircuits.Cash.L.refute _ _ q382) rfl
                                       have q386 := fun (q276 : RankCircuits.Cash.L.D q277 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q279 _ 5 _ q276 q280 (RankCircuits.Cash.L.refute _ _ q384) rfl
                                       have q388 := fun (q271 : RankCircuits.Cash.L.D q272 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q274 _ 5 _ q271 q275 (RankCircuits.Cash.L.refute _ _ q386) rfl
                                       have q390 := fun (q266 : RankCircuits.Cash.L.D q267 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q269 _ 5 _ q266 q270 (RankCircuits.Cash.L.refute _ _ q388) rfl
                                       have q392 := fun (q263 : RankCircuits.Cash.L.D q243 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q265 _ _ _ q263 (@RankCircuits.Cash.L.topD ℝ q4 q243) (RankCircuits.Cash.L.refute _ _ q390) rfl
                                       have q394 := fun (q242 : RankCircuits.Cash.L.D q249 3) => RankCircuits.Cash.L.orClash _ _ _ _ q262 (RankCircuits.Cash.L.refute _ _ q392) q242
                                       have q395 := @RankCircuits.Cash.L.unpackD ℝ q4 q249 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q394)
                                       have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 62499374⟩) (⟨0, 2, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                                       have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 62499374⟩) (⟨2, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q244) (@Eq.refl Bool true)
                                       have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 62499374⟩) (⟨0, 2, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q247) (@Eq.refl Bool true)
                                       let q399 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 62499374⟩ q244
                                       let q400 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 62499374⟩ q247
                                       have q401 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@RankCircuits.Cash.Proof.aj ℝ q4 q399 q400)
                                       have q402 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q399 q400) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 62499374⟩ q248)
                                       have q403 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q401 q396 q402
                                       have q404 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q236 q241) (RankCircuits.Cash.Proof.heqMul _ _ _ q395 q403)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q239 q240 _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q399 q400 q239 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q239 q399) (@RankCircuits.Cash.Proof.aj ℝ _ _ q400))
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ q240 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q405 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 2 RankCircuits.Cash.Proof.eps)
                                       have q406 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q405
                                       have q407 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q248 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q408 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q248 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q409 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q405) 1 RankCircuits.Cash.Proof.eps
                                       let q410 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q409
                                       have q411 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q408 (@RankCircuits.Cash.Proof.azr ℝ q4 q410)
                                       have q412 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q255 q406 q300 q407 q411
                                       have q413 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q412)
                                       have q414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 62499374⟩) (⟨2048, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q409) (@Eq.refl Bool true)
                                       have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 62499374⟩) (⟨0, 4096, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                                       let q416 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 62499374⟩ q409
                                       let q417 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 62499374⟩ q248
                                       have q418 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q414 q415 (@RankCircuits.Cash.Proof.aj ℝ q4 q416 q417)
                                       have q419 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                       have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q26) rfl
                                       let q421 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
                                       have q422 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q421
                                       let q423 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps)
                                       have q424 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q423
                                       let q425 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q421) 1 RankCircuits.Cash.Proof.eps
                                       have q426 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q425 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q427 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q425 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q428 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q423) 1 RankCircuits.Cash.Proof.eps
                                       let q429 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q428
                                       have q430 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q427 (@RankCircuits.Cash.Proof.azl ℝ q4 q429)
                                       have q431 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q422 q424 q420 q426 q430
                                       have q432 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q428 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q433 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q427 q432 q114
                                       have q434 := RankCircuits.Cash.L.negD _ _ 4 q433 (RankCircuits.Cash.L.packD _ _ q431)
                                       have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q425) (@Eq.refl Bool true)
                                       have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q428) rfl
                                       let q437 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q425
                                       let q438 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q428
                                       have q439 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q435 q436 (@RankCircuits.Cash.Proof.aj ℝ q4 q437 q438)
                                       have q440 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q439 q434
                                       have q441 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q437 q438) RankCircuits.Cash.Proof.Kind.eq q440
                                       have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 624⟩) (⟨0, 256, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q425) rfl
                                       have q443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 624⟩) (⟨128, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q428) rfl
                                       let q444 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 624⟩ q425
                                       let q445 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 624⟩ q428
                                       have q446 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q442 q443 (@RankCircuits.Cash.Proof.aj ℝ q4 q444 q445)
                                       have q447 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q413 q418) (RankCircuits.Cash.Proof.heqMul _ _ _ q441 q446)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q416 q417 q444 q445 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q416 q444) (@RankCircuits.Cash.Proof.aj ℝ _ q417 q445) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q448 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1562 RankCircuits.Cash.Proof.eps)
                                       have q449 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q448
                                       let q450 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q448) 1 RankCircuits.Cash.Proof.eps
                                       have q451 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q450 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q452 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q450 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q453 := @RankCircuits.Cash.Proof.left1 ℝ _ q256 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q450) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q450) RankCircuits.Cash.Proof.z q256 q452
                                         (@RankCircuits.Cash.Proof.azr ℝ q4 q256)
                                       have q454 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q449 q250 q331 q451 q453
                                       have q455 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q454)
                                       have q456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 62499374⟩) (⟨2, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q247) rfl
                                       have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 62499374⟩) (⟨0, 4, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q450) (@Eq.refl Bool true)
                                       let q458 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 62499374⟩ q247
                                       let q459 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 62499374⟩ q450
                                       have q460 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q456 q457 (@RankCircuits.Cash.Proof.aj ℝ q4 q458 q459)
                                       have q461 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q272
                                       have q462 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q277
                                       let q463 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q272) 1 RankCircuits.Cash.Proof.eps
                                       have q464 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q463 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q465 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q463 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q466 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q277) 1 RankCircuits.Cash.Proof.eps
                                       let q467 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q466
                                       have q468 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q465 (@RankCircuits.Cash.Proof.azr ℝ q4 q467)
                                       have q469 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q461 q462 q274 q464 q468
                                       have q470 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q469)
                                       have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 249997499⟩) (⟨1, 0, 249997499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q466) (@Eq.refl Bool true)
                                       have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 249997499⟩) (⟨0, 1, 124998749⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q463) (@Eq.refl Bool true)
                                       let q473 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 249997499⟩ q466
                                       let q474 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 124998749⟩ q463
                                       have q475 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q471 q472 (@RankCircuits.Cash.Proof.aj ℝ q4 q473 q474)
                                       have q476 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q455 q460) (RankCircuits.Cash.Proof.heqMul _ _ _ q470 q475)
                                         (@RankCircuits.Cash.Proof.right0 ℝ _ q473 q474 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q458 q459 q473 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q458 q473) (@RankCircuits.Cash.Proof.aj ℝ _ _ q459))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q474))
                                       have q477 := RankCircuits.Cash.Proof.preB q5 _ _ _ 625 625 q26
                                       have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q477 rfl
                                       let q479 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 625 RankCircuits.Cash.Proof.eps)
                                       have q480 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q479
                                       let q481 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1250 RankCircuits.Cash.Proof.eps)
                                       have q482 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q481
                                       let q483 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q479) 1 RankCircuits.Cash.Proof.eps
                                       have q484 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q483 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q485 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q483 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q486 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q481) 1 RankCircuits.Cash.Proof.eps
                                       let q487 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q486
                                       have q488 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q485 (@RankCircuits.Cash.Proof.azl ℝ q4 q487)
                                       have q489 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q480 q482 q478 q484 q488
                                       have q490 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q486 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q491 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q485 q490 q114
                                       have q492 := RankCircuits.Cash.L.negD _ _ 4 q491 (RankCircuits.Cash.L.packD _ _ q489)
                                       have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q483) (@Eq.refl Bool true)
                                       have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q486) rfl
                                       let q495 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q483
                                       let q496 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q486
                                       have q497 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q493 q494 (@RankCircuits.Cash.Proof.aj ℝ q4 q495 q496)
                                       have q498 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q497 q492
                                       have q499 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q495 q496) RankCircuits.Cash.Proof.Kind.eq q498
                                       have q500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 624⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q483) rfl
                                       have q501 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 624⟩) (⟨1, 0, 1249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q486) rfl
                                       let q502 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q483
                                       let q503 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1249⟩ q486
                                       have q504 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q500 q501 (@RankCircuits.Cash.Proof.aj ℝ q4 q502 q503)
                                       let q505 := RankCircuits.Cash.Proof.node q458 q473
                                       let q506 := RankCircuits.Cash.Proof.node q505 q502
                                       have q507 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q505 q502) (@RankCircuits.Cash.Proof.aj ℝ q4 q506 q459)
                                       let q508 := RankCircuits.Cash.Proof.node q506 q459
                                       have q509 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q507 (@RankCircuits.Cash.Proof.aj ℝ q4 q508 q474)
                                       have q510 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q508 q474) q503
                                       have q511 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q509 q510
                                       have q512 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q476 (RankCircuits.Cash.Proof.heqMul _ _ _ q499 q504) q511
                                       let q513 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 781 RankCircuits.Cash.Proof.eps)
                                       have q514 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q513
                                       let q515 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q513) 1 RankCircuits.Cash.Proof.eps
                                       have q516 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q515 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q517 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q515 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q518 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q450)
                                       have q519 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q517 q518
                                       have q520 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q514 q449 q328 q516 q519
                                       have q521 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q520)
                                       have q522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 62499374⟩) (⟨4, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q450) rfl
                                       have q523 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 62499374⟩) (⟨0, 8, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q515) (@Eq.refl Bool true)
                                       let q524 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 62499374⟩ q515
                                       have q525 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 62499374⟩ q450) q524
                                       have q526 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q522 q523 q525
                                       have q527 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q450 (⟨0, 4, 62499374⟩) (⟨4, 0, 62499374⟩) rfl
                                       have q528 := @RankCircuits.Cash.Proof.left1 ℝ _ q506 q459 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 62499374⟩ q450) RankCircuits.Cash.Proof.z q506 q527 (@RankCircuits.Cash.Proof.azr ℝ q4 q506)
                                       have q529 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q528 (@RankCircuits.Cash.Proof.aj ℝ q4 q506 q474)
                                       have q530 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q506 q474) (RankCircuits.Cash.Proof.node q503 q524)
                                       have q531 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q529 (@RankCircuits.Cash.Proof.aj ℝ q4 q503 q524) q530
                                       have q532 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q512 (RankCircuits.Cash.Proof.heqMul _ _ _ q521 q526) q531
                                       have q533 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q447 q532 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.right0 ℝ _ q506 q474 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q506) (@RankCircuits.Cash.Proof.aj ℝ _ _ q474)) (@RankCircuits.Cash.Proof.both ℝ _ q417 q445 q503 q524 _ _ _
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ q417 q503) (@RankCircuits.Cash.Proof.aj ℝ _ q445 q524) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q534 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 12 RankCircuits.Cash.Proof.eps)
                                       have q535 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q534
                                       let q536 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 24 RankCircuits.Cash.Proof.eps)
                                       have q537 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q536
                                       let q538 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q534) 1 RankCircuits.Cash.Proof.eps
                                       have q539 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q538 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q540 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q538 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q541 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q536) 1 RankCircuits.Cash.Proof.eps
                                       let q542 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q541
                                       have q543 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q540 (@RankCircuits.Cash.Proof.azr ℝ q4 q542)
                                       have q544 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q535 q537 q308 q539 q543
                                       have q545 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q544)
                                       have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 62499374⟩) (⟨256, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) (@Eq.refl Bool true)
                                       have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 62499374⟩) (⟨0, 512, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q538) (@Eq.refl Bool true)
                                       let q548 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 62499374⟩ q541
                                       let q549 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 62499374⟩ q538
                                       have q550 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q547 (@RankCircuits.Cash.Proof.aj ℝ q4 q548 q549)
                                       have q551 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q267
                                       let q552 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q267) 1 RankCircuits.Cash.Proof.eps
                                       have q553 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q552 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q554 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q552 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q555 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q463)
                                       have q556 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q554 q555
                                       have q557 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q551 q461 q269 q553 q556
                                       have q558 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q557)
                                       have q559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 124998749⟩) (⟨1, 0, 124998749⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q463) rfl
                                       have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 124998749⟩) (⟨0, 1, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q552) (@Eq.refl Bool true)
                                       let q561 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 124998749⟩ q463
                                       let q562 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 62499374⟩ q552
                                       have q563 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q559 q560 (@RankCircuits.Cash.Proof.aj ℝ q4 q561 q562)
                                       let q565 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 38 RankCircuits.Cash.Proof.eps)
                                       let q566 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q565) 1 RankCircuits.Cash.Proof.eps
                                       let q567 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q566
                                       let q568 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 39 RankCircuits.Cash.Proof.eps)
                                       let q569 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q568) 1 RankCircuits.Cash.Proof.eps
                                       let q570 := RankCircuits.Cash.Proof.node q567 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q569) q9)
                                       have q571 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q565
                                       have q572 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q568
                                       have q573 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 38 1 q26) rfl
                                       have q574 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q566 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q575 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q569
                                       have q576 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q203 (@RankCircuits.Cash.Proof.azr ℝ q4 q575)
                                       have q577 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q574 q576 (@RankCircuits.Cash.Proof.azl ℝ q4 q575)
                                       have q578 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q571 q10 q572 q573 (@RankCircuits.Cash.Proof.aj ℝ q4 q567 q9) q577
                                       have q581 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 19 19 q26) rfl
                                       let q583 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 19 RankCircuits.Cash.Proof.eps)
                                       have q584 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 18 1 q26) rfl
                                       let q586 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 18 RankCircuits.Cash.Proof.eps)
                                       have q587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 9 9 q26) rfl
                                       let q589 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 9 RankCircuits.Cash.Proof.eps)
                                       have q590 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 1 q26) rfl
                                       let q592 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 8 RankCircuits.Cash.Proof.eps)
                                       have q593 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q26) rfl
                                       have q596 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q26) rfl
                                       have q598 := fun (q595 : RankCircuits.Cash.L.D q421 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q596 _ _ _ (RankCircuits.Cash.L.refute _ _ q209) (RankCircuits.Cash.L.refute _ _ q209) q595 rfl
                                       have q600 := fun (q594 : RankCircuits.Cash.L.D q423 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q420 _ _ _ (RankCircuits.Cash.L.refute _ _ q598) (RankCircuits.Cash.L.refute _ _ q598) q594 rfl
                                       have q602 := fun (q591 : RankCircuits.Cash.L.D q592 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q593 _ _ _ (RankCircuits.Cash.L.refute _ _ q600) (RankCircuits.Cash.L.refute _ _ q600) q591 rfl
                                       have q604 := fun (q588 : RankCircuits.Cash.L.D q589 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q590 _ _ _ (RankCircuits.Cash.L.refute _ _ q602) (RankCircuits.Cash.L.refute _ _ q209) q588 rfl
                                       have q606 := fun (q585 : RankCircuits.Cash.L.D q586 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q587 _ _ _ (RankCircuits.Cash.L.refute _ _ q604) (RankCircuits.Cash.L.refute _ _ q604) q585 rfl
                                       have q608 := fun (q582 : RankCircuits.Cash.L.D q583 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q584 _ _ _ (RankCircuits.Cash.L.refute _ _ q606) (RankCircuits.Cash.L.refute _ _ q209) q582 rfl
                                       have q610 := fun (q580 : RankCircuits.Cash.L.D q565 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q581 _ _ _ (RankCircuits.Cash.L.refute _ _ q608) (RankCircuits.Cash.L.refute _ _ q608) q580 rfl
                                       have q612 := fun (q579 : RankCircuits.Cash.L.D q568 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q573 _ _ _ (RankCircuits.Cash.L.refute _ _ q610) (RankCircuits.Cash.L.refute _ _ q209) q579 rfl
                                       have q613 := @RankCircuits.Cash.L.weaken ℝ _ q568 1 3 rfl (RankCircuits.Cash.L.refute _ _ q612)
                                       have q614 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q566 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q615 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q569 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q616 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q617 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q615 q616 q114
                                       have q618 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q614 q617 q114
                                       have q620 := fun (q564 : RankCircuits.Cash.L.D q570 3) => RankCircuits.Cash.L.orClash _ _ _ _ q578 q613 (RankCircuits.Cash.L.negD _ _ _ q618 q564)
                                       have q621 := @RankCircuits.Cash.L.unpackD ℝ q4 q570 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q620)
                                       have q622 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q566) (@Eq.refl Bool true)
                                       have q623 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 624⟩) (⟨16, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q569) rfl
                                       have q624 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                       have q625 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q623 q624 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q626 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 624⟩ q569
                                       let q627 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q8
                                       let q628 := RankCircuits.Cash.Proof.node q626 q627
                                       have q629 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q566) q628
                                       have q630 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q622 q625 q629
                                       have q631 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q558 q563) (RankCircuits.Cash.Proof.heqMul _ _ _ q621 q630) (@RankCircuits.Cash.Proof.left0 ℝ _ q561 q562 _ _ _
                                         (@RankCircuits.Cash.Proof.right0 ℝ _ _ q628 q561 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q561 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q628)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q562))
                                       have q632 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q583
                                       let q633 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q583) 1 RankCircuits.Cash.Proof.eps
                                       have q634 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q633 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q635 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q633 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q636 := @RankCircuits.Cash.Proof.left1 ℝ _ q567 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q633) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q633) RankCircuits.Cash.Proof.z q567 q635
                                         (@RankCircuits.Cash.Proof.azr ℝ q4 q567)
                                       have q637 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q632 q571 q581 q634 q636
                                       have q638 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q637)
                                       have q639 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 624⟩) (⟨16, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q566) rfl
                                       have q640 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q633) (@Eq.refl Bool true)
                                       let q641 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q633
                                       have q642 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 624⟩ q566) q641
                                       have q643 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q639 q640 q642
                                       have q644 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q566 (⟨0, 16, 624⟩) (⟨16, 0, 624⟩) rfl
                                       have q645 := @RankCircuits.Cash.Proof.left1 ℝ _ q561 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q566) (RankCircuits.Cash.Proof.leaf ⟨16, 0, 624⟩ q566) RankCircuits.Cash.Proof.z q561 q644
                                         (@RankCircuits.Cash.Proof.azr ℝ q4 q561)
                                       have q646 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q645 (@RankCircuits.Cash.Proof.aj ℝ q4 q561 q641)
                                       let q647 := RankCircuits.Cash.Proof.node q561 q641
                                       have q648 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q646 (@RankCircuits.Cash.Proof.aj ℝ q4 q647 q628)
                                       have q649 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q647 q628) q562
                                       have q650 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q648 q649
                                       have q651 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q631 (RankCircuits.Cash.Proof.heqMul _ _ _ q638 q643) q650
                                       let q652 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 97 RankCircuits.Cash.Proof.eps)
                                       have q653 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q652
                                       let q654 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 194 RankCircuits.Cash.Proof.eps)
                                       have q655 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q654
                                       let q656 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q652) 1 RankCircuits.Cash.Proof.eps
                                       have q657 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q656 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q658 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q656 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q659 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q654) 1 RankCircuits.Cash.Proof.eps
                                       let q660 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q659
                                       have q661 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q658 (@RankCircuits.Cash.Proof.azr ℝ q4 q660)
                                       have q662 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q653 q655 q315 q657 q661
                                       have q663 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q662)
                                       have q664 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 62499374⟩) (⟨32, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q659) (@Eq.refl Bool true)
                                       have q665 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 62499374⟩) (⟨0, 64, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q656) (@Eq.refl Bool true)
                                       let q666 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 62499374⟩ q659
                                       let q667 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 62499374⟩ q656
                                       have q668 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q664 q665 (@RankCircuits.Cash.Proof.aj ℝ q4 q666 q667)
                                       have q669 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q651 (RankCircuits.Cash.Proof.heqMul _ _ _ q663 q668) (@RankCircuits.Cash.Proof.both ℝ _ _ q562 q666 q667 _ _ _
                                         (@RankCircuits.Cash.Proof.left0 ℝ _ q647 q628 q666 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q647 q666) (@RankCircuits.Cash.Proof.aj ℝ _ _ q628)) (@RankCircuits.Cash.Proof.aj ℝ _ q562 q667)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q670 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q545 q550) q669 (@RankCircuits.Cash.Proof.both ℝ _ q548 q549 _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.right0 ℝ _ _ q628 q548 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q548 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q628)) (@RankCircuits.Cash.Proof.right1 ℝ _ q562 q667 q549 _ _
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ q549 q667) (@RankCircuits.Cash.Proof.aj ℝ _ q562 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q671 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q463 (⟨0, 1, 124998749⟩) (⟨1, 0, 124998749⟩) rfl
                                       have q672 := @RankCircuits.Cash.Proof.right0 ℝ _ q561 q641 q474 RankCircuits.Cash.Proof.z q641 q671 (@RankCircuits.Cash.Proof.azl ℝ q4 q641)
                                       let q673 := RankCircuits.Cash.Proof.node q641 q666
                                       have q674 := @RankCircuits.Cash.Proof.right0 ℝ _ q647 q666 q474 q641 q673 q672 (@RankCircuits.Cash.Proof.aj ℝ q4 q641 q666)
                                       have q675 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q674 (@RankCircuits.Cash.Proof.aj ℝ q4 q548 q673)
                                       let q676 := RankCircuits.Cash.Proof.node q416 q444
                                       let q677 := RankCircuits.Cash.Proof.node q676 q506
                                       let q678 := RankCircuits.Cash.Proof.node q548 q673
                                       have q679 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q675 (@RankCircuits.Cash.Proof.aj ℝ q4 q677 q678)
                                       let q680 := RankCircuits.Cash.Proof.node q417 q626
                                       have q681 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q417 q626) (@RankCircuits.Cash.Proof.aj ℝ q4 q503 q680)
                                       let q682 := RankCircuits.Cash.Proof.node q524 q627
                                       have q683 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q524 q627) (@RankCircuits.Cash.Proof.aj ℝ q4 q445 q682)
                                       let q684 := RankCircuits.Cash.Proof.node q503 q680
                                       let q685 := RankCircuits.Cash.Proof.node q445 q682
                                       have q686 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q681 q683 (@RankCircuits.Cash.Proof.aj ℝ q4 q684 q685)
                                       let q687 := RankCircuits.Cash.Proof.node q677 q678
                                       let q688 := RankCircuits.Cash.Proof.node q684 q685
                                       have q689 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q679 q686 (@RankCircuits.Cash.Proof.aj ℝ q4 q687 q688)
                                       let q690 := RankCircuits.Cash.Proof.node q667 q549
                                       let q691 := RankCircuits.Cash.Proof.node q562 q690
                                       have q692 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q687 q688) q691
                                       have q693 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q689 q692
                                       have q694 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q533 q670 q693
                                       have q695 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q247 (⟨0, 2, 62499374⟩) (⟨2, 0, 62499374⟩) rfl
                                       have q696 := @RankCircuits.Cash.Proof.right0 ℝ _ q458 q473 q400 RankCircuits.Cash.Proof.z q473 q695 (@RankCircuits.Cash.Proof.azl ℝ q4 q473)
                                       let q697 := RankCircuits.Cash.Proof.node q473 q502
                                       have q698 := @RankCircuits.Cash.Proof.right0 ℝ _ q505 q502 q400 q473 q697 q696 (@RankCircuits.Cash.Proof.aj ℝ q4 q473 q502)
                                       have q699 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q698 (@RankCircuits.Cash.Proof.aj ℝ q4 q676 q697)
                                       let q700 := RankCircuits.Cash.Proof.node q676 q697
                                       have q701 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q699 (@RankCircuits.Cash.Proof.aj ℝ q4 q700 q678)
                                       let q702 := RankCircuits.Cash.Proof.node q239 q399
                                       let q703 := RankCircuits.Cash.Proof.node q700 q678
                                       have q704 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q701 (@RankCircuits.Cash.Proof.aj ℝ q4 q702 q703)
                                       have q705 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 2, 62499374⟩) (⟨0, 4096, 62499374⟩) (⟨0, 1366, 20833124⟩) rfl
                                       let q706 := RankCircuits.Cash.Proof.leaf ⟨0, 1366, 20833124⟩ q248
                                       have q707 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q705 (@RankCircuits.Cash.Proof.aj ℝ q4 q706 q626)
                                       let q708 := RankCircuits.Cash.Proof.node q706 q626
                                       have q709 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q707 (@RankCircuits.Cash.Proof.aj ℝ q4 q708 q240)
                                       let q710 := RankCircuits.Cash.Proof.node q708 q240
                                       have q711 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q709 (@RankCircuits.Cash.Proof.aj ℝ q4 q503 q710)
                                       let q712 := RankCircuits.Cash.Proof.node q503 q710
                                       have q713 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q711 (@RankCircuits.Cash.Proof.aj ℝ q4 q712 q685)
                                       have q714 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q704 q713 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q715 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q702 q703) (RankCircuits.Cash.Proof.node q712 q685)) q691
                                       have q716 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q714 q715
                                       have q717 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q404 q694 q716
                                       have q718 := RankCircuits.Cash.Proof.preB q5 _ _ _ 5000 5000 q26
                                       have q719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q718 rfl
                                       let q720 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 5000 RankCircuits.Cash.Proof.eps)
                                       have q721 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q720
                                       let q722 := RankCircuits.Cash.Proof.pre q5 10000 RankCircuits.Cash.Proof.eps
                                       let q723 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q722
                                       have q724 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q723
                                       let q725 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q720) 1 RankCircuits.Cash.Proof.eps
                                       have q726 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q725 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q727 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q725 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q728 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q723) 1 RankCircuits.Cash.Proof.eps
                                       have q729 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q728)
                                       have q730 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q727 q729
                                       have q731 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q721 q724 q719 q726 q730
                                       have q732 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q728 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q733 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q727 q732 q114
                                       have q734 := RankCircuits.Cash.L.negD _ _ 4 q733 (RankCircuits.Cash.L.packD _ _ q731)
                                       have q735 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q725) (@Eq.refl Bool true)
                                       have q736 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q728) rfl
                                       let q737 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q725
                                       let q738 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q728
                                       have q739 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q735 q736 (@RankCircuits.Cash.Proof.aj ℝ q4 q737 q738)
                                       have q740 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q739 q734
                                       have q741 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q737 q738) RankCircuits.Cash.Proof.Kind.eq q740
                                       have q742 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4999⟩) (⟨0, 1, 4999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q725) rfl
                                       have q743 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 4999⟩) (⟨1, 0, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q728) rfl
                                       let q744 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 4999⟩ q725
                                       let q745 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 9999⟩ q728
                                       have q746 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q742 q743 (@RankCircuits.Cash.Proof.aj ℝ q4 q744 q745)
                                       have q747 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q282
                                       have q748 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q287)
                                       let q749 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q282) 1 RankCircuits.Cash.Proof.eps
                                       have q750 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q749 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q751 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q749 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q752 := RankCircuits.Cash.Proof.pre (Real.log q287) 1 RankCircuits.Cash.Proof.eps
                                       let q753 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q752
                                       have q754 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q751 (@RankCircuits.Cash.Proof.azr ℝ q4 q753)
                                       have q755 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q747 (RankCircuits.Cash.L.linkGiven _ _ _ q338 q748) q284 q750 q754
                                       have q756 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q755)
                                       have q757 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999989999⟩) (⟨1, 0, 999989999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q752) (@Eq.refl Bool true)
                                       have q758 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 999989999⟩) (⟨0, 1, 499994999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q749) (@Eq.refl Bool true)
                                       let q759 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999989999⟩ q752
                                       let q760 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 499994999⟩ q749
                                       have q761 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q757 q758 (@RankCircuits.Cash.Proof.aj ℝ q4 q759 q760)
                                       have q762 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q741 q746) (RankCircuits.Cash.Proof.heqMul _ _ _ q756 q761)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q744 q745 q759 q760 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q744 q759) (@RankCircuits.Cash.Proof.ajs ℝ _ q745 q760) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q763 := RankCircuits.Cash.Proof.preB q5 _ _ _ 1250 1250 q26
                                       have q764 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q763 rfl
                                       have q765 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q486 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q766 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2500 RankCircuits.Cash.Proof.eps)
                                       have q767 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q766
                                       have q768 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q486 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q769 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q766) 1 RankCircuits.Cash.Proof.eps
                                       have q770 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q769)
                                       have q771 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q768 q770
                                       have q772 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q482 q767 q764 q765 q771
                                       have q773 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q769 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q774 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q486) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q769) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q486)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q769) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q768 q773 q114
                                       have q775 := RankCircuits.Cash.L.negD _ _ 4 q774 (RankCircuits.Cash.L.packD _ _ q772)
                                       have q776 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q486) rfl
                                       have q777 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q769) (@Eq.refl Bool true)
                                       let q778 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q769
                                       have q779 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q776 q777 (@RankCircuits.Cash.Proof.aj ℝ q4 q487 q778)
                                       have q780 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q779 q775
                                       have q781 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q487 q778) RankCircuits.Cash.Proof.Kind.eq q780
                                       have q782 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1249⟩) (⟨0, 1, 1249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q486) rfl
                                       have q783 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1249⟩) (⟨1, 0, 2499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q769) rfl
                                       let q784 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1249⟩ q486
                                       let q785 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2499⟩ q769
                                       have q786 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q782 q783 (@RankCircuits.Cash.Proof.aj ℝ q4 q784 q785)
                                       let q787 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 390 RankCircuits.Cash.Proof.eps)
                                       have q788 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q787
                                       let q789 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 780 RankCircuits.Cash.Proof.eps)
                                       have q790 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q789
                                       let q791 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q787) 1 RankCircuits.Cash.Proof.eps
                                       have q792 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q791 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q793 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q791 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q794 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q789) 1 RankCircuits.Cash.Proof.eps
                                       let q795 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q794
                                       have q796 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q793 (@RankCircuits.Cash.Proof.azr ℝ q4 q795)
                                       have q797 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q788 q790 q323 q792 q796
                                       have q798 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q797)
                                       have q799 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 62499374⟩) (⟨8, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q794) (@Eq.refl Bool true)
                                       have q800 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 62499374⟩) (⟨0, 16, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q791) (@Eq.refl Bool true)
                                       let q801 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 62499374⟩ q794
                                       let q802 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 62499374⟩ q791
                                       have q803 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q799 q800 (@RankCircuits.Cash.Proof.aj ℝ q4 q801 q802)
                                       have q804 := RankCircuits.Cash.Proof.preB q5 _ _ _ 312 312 q26
                                       have q805 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q804 rfl
                                       let q806 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 312 RankCircuits.Cash.Proof.eps)
                                       have q807 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q806
                                       let q808 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 624 RankCircuits.Cash.Proof.eps)
                                       have q809 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q808
                                       let q810 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q806) 1 RankCircuits.Cash.Proof.eps
                                       have q811 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q810 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q812 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q810 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q813 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q808) 1 RankCircuits.Cash.Proof.eps
                                       let q814 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q813
                                       have q815 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q812 (@RankCircuits.Cash.Proof.azl ℝ q4 q814)
                                       have q816 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q807 q809 q805 q811 q815
                                       have q817 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q813 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q818 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q812 q817 q114
                                       have q819 := RankCircuits.Cash.L.negD _ _ 4 q818 (RankCircuits.Cash.L.packD _ _ q816)
                                       have q820 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q810) (@Eq.refl Bool true)
                                       have q821 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q813) rfl
                                       let q822 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q810
                                       let q823 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q813
                                       have q824 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q820 q821 (@RankCircuits.Cash.Proof.aj ℝ q4 q822 q823)
                                       have q825 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q824 q819
                                       have q826 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q822 q823) RankCircuits.Cash.Proof.Kind.eq q825
                                       have q827 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 624⟩) (⟨0, 2, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q810) rfl
                                       have q828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 624⟩) (⟨1, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q813) rfl
                                       let q829 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 624⟩ q810
                                       let q830 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 624⟩ q813
                                       have q831 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q827 q828 (@RankCircuits.Cash.Proof.aj ℝ q4 q829 q830)
                                       have q832 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q798 q803) (RankCircuits.Cash.Proof.heqMul _ _ _ q826 q831)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q801 q802 q829 q830 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q801 q829) (@RankCircuits.Cash.Proof.ajs ℝ _ q802 q830) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q833 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q781 q786) q832 (@RankCircuits.Cash.Proof.left0 ℝ _ q784 q785 _ _ _
                                         (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q784 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q784 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q785))
                                       have q834 := And.right (And.right (RankCircuits.Cash.L.Rules.inv p.L))
                                       have q835 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q836 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q2)
                                       let q837 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
                                       have q838 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q837 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q839 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q837
                                       have q840 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q248) q839
                                       have q841 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q254 q835) (RankCircuits.Cash.Proof.normNeg _ _ _ q836 q838) q840
                                       have q842 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q841 q834
                                       have q843 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q837 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q844 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q258 q843 q114
                                       have q845 := RankCircuits.Cash.L.negD _ _ 4 q844 (RankCircuits.Cash.L.packD _ _ q842)
                                       let q846 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q837
                                       have q847 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q257 q846) RankCircuits.Cash.Proof.Kind.eq q845
                                       have q848 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999989999⟩) (⟨1, 0, 999989999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                                       have q849 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999989999⟩) (⟨1, 0, 999989999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q837) rfl
                                       have q850 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q848 q849 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q851 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 39 39 q26) rfl
                                       have q852 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q569 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q853 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 78 RankCircuits.Cash.Proof.eps)
                                       have q854 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q853
                                       have q855 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q569 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q856 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q853) 1 RankCircuits.Cash.Proof.eps
                                       let q857 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q856
                                       have q858 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q855 (@RankCircuits.Cash.Proof.azl ℝ q4 q857)
                                       have q859 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q572 q854 q851 q852 q858
                                       have q860 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q856 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q861 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q855 q860 q114
                                       have q862 := RankCircuits.Cash.L.negD _ _ 4 q861 (RankCircuits.Cash.L.packD _ _ q859)
                                       have q863 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q569) rfl
                                       have q864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q856) rfl
                                       have q865 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q863 q864 (@RankCircuits.Cash.Proof.aj ℝ _ q575 _)
                                       have q866 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q865 q862
                                       have q867 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q575 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q856)) RankCircuits.Cash.Proof.Kind.eq q866
                                       have q868 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q569) rfl
                                       have q869 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 624⟩) (⟨8, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q856) rfl
                                       have q870 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q868 q869 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q871 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q847 q850) (RankCircuits.Cash.Proof.heqMul _ _ _ q867 q870) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q872 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q541 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q873 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q874 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q229)
                                       have q875 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q873 q874
                                       have q876 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q537 q225 q310 q872 q875
                                       have q877 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q878 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q541) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q229) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q541)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q229) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q873 q877 q114
                                       have q879 := RankCircuits.Cash.L.negD _ _ 4 q878 (RankCircuits.Cash.L.packD _ _ q876)
                                       have q880 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                       have q881 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q229) rfl
                                       let q882 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q229
                                       have q883 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q880 q881 (@RankCircuits.Cash.Proof.aj ℝ q4 q542 q882)
                                       have q884 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q883 q879
                                       have q885 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q542 q882) RankCircuits.Cash.Proof.Kind.eq q884
                                       have q886 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 62499374⟩) (⟨0, 256, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q541) rfl
                                       have q887 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 62499374⟩) (⟨128, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q229) rfl
                                       let q888 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 62499374⟩ q541
                                       let q889 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 62499374⟩ q229
                                       have q890 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q886 q887 (@RankCircuits.Cash.Proof.aj ℝ q4 q888 q889)
                                       have q891 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q871 (RankCircuits.Cash.Proof.heqMul _ _ _ q885 q890) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ q888 q889 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q889) (@RankCircuits.Cash.Proof.aj ℝ _ q888 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q892 := RankCircuits.Cash.Proof.node q784 (RankCircuits.Cash.Proof.node q801 q829)
                                       let q893 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q569
                                       let q894 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999989999⟩ q248) q893) q889
                                       let q895 := RankCircuits.Cash.Proof.node q892 q894
                                       let q896 := RankCircuits.Cash.Proof.node q830 q802
                                       have q897 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q892 q894) (@RankCircuits.Cash.Proof.aj ℝ q4 q895 q896)
                                       let q898 := RankCircuits.Cash.Proof.node q895 q896
                                       have q899 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q897 (@RankCircuits.Cash.Proof.aj ℝ q4 q888 q898)
                                       let q900 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999989999⟩ q837
                                       let q901 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 624⟩ q856
                                       let q902 := RankCircuits.Cash.Proof.node q900 q785
                                       have q903 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q785 q900) (@RankCircuits.Cash.Proof.aj ℝ q4 q901 q902)
                                       have q904 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q888 q898) (RankCircuits.Cash.Proof.node q901 q902)
                                       have q905 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q899 q903 q904
                                       have q906 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q833 q891 q905
                                       let q907 := RankCircuits.Cash.Proof.node q744 q759
                                       let q908 := RankCircuits.Cash.Proof.node q907 q895
                                       have q909 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q907 q895) (@RankCircuits.Cash.Proof.aj ℝ q4 q908 q896)
                                       let q910 := RankCircuits.Cash.Proof.node q908 q896
                                       have q911 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q909 (@RankCircuits.Cash.Proof.aj ℝ q4 q888 q910)
                                       let q912 := RankCircuits.Cash.Proof.node q760 q745
                                       let q913 := RankCircuits.Cash.Proof.node q901 q912
                                       have q914 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q912 q901) (@RankCircuits.Cash.Proof.aj ℝ q4 q913 q902)
                                       let q915 := RankCircuits.Cash.Proof.node q913 q902
                                       have q916 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q888 q910) q915
                                       have q917 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q911 q914 q916
                                       have q918 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q762 q906 q917
                                       let q920 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 195 RankCircuits.Cash.Proof.eps)
                                       let q921 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q920) 1 RankCircuits.Cash.Proof.eps
                                       let q922 := RankCircuits.Cash.Proof.node q660 (RankCircuits.Cash.Proof.node q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q921))
                                       have q923 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q920
                                       have q924 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q925 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q921
                                       have q926 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q258 (@RankCircuits.Cash.Proof.azl ℝ q4 q925)
                                       have q927 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q924 q926 (@RankCircuits.Cash.Proof.azl ℝ q4 q925)
                                       have q928 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q655 q255 q923 q317 (@RankCircuits.Cash.Proof.aj ℝ q4 q660 q257) q927
                                       have q931 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q320)
                                       let q933 := RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps
                                       let q934 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q933
                                       have q937 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q328)
                                       have q940 := fun (q938 : RankCircuits.Cash.L.D q246 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q253 _ _ _ q938 (@RankCircuits.Cash.L.topD ℝ q4 q934) (RankCircuits.Cash.L.refute _ _ q392) rfl
                                       have q941 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q331)
                                       have q942 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q940) q941
                                       have q944 := fun (q936 : RankCircuits.Cash.L.D q448 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q331 _ 5 _ q936 q937 q942 rfl
                                       have q946 := fun (q935 : RankCircuits.Cash.L.D q513 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q328 _ _ _ q935 (@RankCircuits.Cash.L.topD ℝ q4 q513) (RankCircuits.Cash.L.refute _ _ q944) rfl
                                       have q948 := fun (q932 : RankCircuits.Cash.L.D q789 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q325 _ _ _ q932 (@RankCircuits.Cash.L.topD ℝ q4 q934) (RankCircuits.Cash.L.refute _ _ q946) rfl
                                       have q949 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q323)
                                       have q950 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q948) q949
                                       have q952 := fun (q930 : RankCircuits.Cash.L.D q787 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q323 _ 5 _ q930 q931 q950 rfl
                                       have q954 := fun (q929 : RankCircuits.Cash.L.D q920 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q320 _ _ _ q929 (@RankCircuits.Cash.L.topD ℝ q4 q920) (RankCircuits.Cash.L.refute _ _ q952) rfl
                                       have q955 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q956 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q921 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q957 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q835 q956 q114
                                       have q958 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q955 q957 q114
                                       have q960 := fun (q919 : RankCircuits.Cash.L.D q922 3) => RankCircuits.Cash.L.orClash _ _ _ _ q928 (RankCircuits.Cash.L.refute _ _ q954) (RankCircuits.Cash.L.negD _ _ _ q958 q919)
                                       have q961 := @RankCircuits.Cash.L.unpackD ℝ q4 q922 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q960)
                                       have q962 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 62499374⟩) (⟨0, 32, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q659) rfl
                                       have q963 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 62499374⟩) (⟨0, 32, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                                       have q964 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 62499374⟩) (⟨32, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q921) rfl
                                       have q965 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q963 q964 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q966 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 62499374⟩ q659
                                       let q967 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 62499374⟩ q921
                                       have q968 := @RankCircuits.Cash.Proof.aj ℝ q4 q966 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 32, 62499374⟩ q248) q967)
                                       have q969 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q962 q965 q968
                                       have q970 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q248 (⟨1, 0, 999989999⟩) (⟨0, 32, 62499374⟩) (⟨0, 511, 999989999⟩) rfl
                                       let q971 := RankCircuits.Cash.Proof.leaf ⟨0, 511, 999989999⟩ q248
                                       have q972 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q970 (@RankCircuits.Cash.Proof.aj ℝ q4 q971 q893)
                                       let q973 := RankCircuits.Cash.Proof.node q971 q893
                                       have q974 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q972 (@RankCircuits.Cash.Proof.aj ℝ q4 q973 q889)
                                       let q975 := RankCircuits.Cash.Proof.node q973 q889
                                       have q976 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q974 (@RankCircuits.Cash.Proof.aj ℝ q4 q892 q975)
                                       let q977 := RankCircuits.Cash.Proof.node q892 q975
                                       have q978 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q976 (@RankCircuits.Cash.Proof.aj ℝ q4 q907 q977)
                                       let q979 := RankCircuits.Cash.Proof.node q907 q977
                                       have q980 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q978 (@RankCircuits.Cash.Proof.aj ℝ q4 q979 q967)
                                       let q981 := RankCircuits.Cash.Proof.node q979 q967
                                       have q982 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q980 (@RankCircuits.Cash.Proof.aj ℝ q4 q981 q896)
                                       let q983 := RankCircuits.Cash.Proof.node q888 q966
                                       let q984 := RankCircuits.Cash.Proof.node q981 q896
                                       have q985 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q888 q966) q982 (@RankCircuits.Cash.Proof.aj ℝ q4 q983 q984)
                                       have q986 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q983 q984) q915
                                       have q987 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q985 q986
                                       have q988 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q918 (RankCircuits.Cash.Proof.heqMul _ _ _ q961 q969) q987
                                       let q990 := RankCircuits.Cash.Proof.node q495 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q813) q206)
                                       have q991 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 624 1 q26) rfl
                                       have q992 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q813 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q993 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q992 q203 q114
                                       have q994 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q993 (@RankCircuits.Cash.Proof.azr ℝ q4 q495)
                                       have q995 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q809 q10 q480 q991 (@RankCircuits.Cash.Proof.aj ℝ q4 q814 q9) q994
                                       have q999 := RankCircuits.Cash.Proof.preB q5 _ _ _ 156 156 q26
                                       have q1000 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q999 rfl
                                       let q1002 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 156 RankCircuits.Cash.Proof.eps)
                                       have q1003 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 78 78 q26) rfl
                                       have q1006 := fun (q1004 : RankCircuits.Cash.L.D q853 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q851 _ _ _ (RankCircuits.Cash.L.refute _ _ q612) (RankCircuits.Cash.L.refute _ _ q612) q1004 rfl
                                       have q1008 := fun (q1001 : RankCircuits.Cash.L.D q1002 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1003 _ _ _ (RankCircuits.Cash.L.refute _ _ q1006)
                                         (RankCircuits.Cash.L.refute _ _ q1006) q1001 rfl
                                       have q1010 := fun (q998 : RankCircuits.Cash.L.D q806 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1000 _ _ _ (RankCircuits.Cash.L.refute _ _ q1008) (RankCircuits.Cash.L.refute _ _ q1008) q998 rfl
                                       have q1012 := fun (q997 : RankCircuits.Cash.L.D q808 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q805 _ _ _ (RankCircuits.Cash.L.refute _ _ q1010) (RankCircuits.Cash.L.refute _ _ q1010) q997 rfl
                                       have q1014 := fun (q996 : RankCircuits.Cash.L.D q479 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q991 _ _ _ (RankCircuits.Cash.L.refute _ _ q1012) (RankCircuits.Cash.L.refute _ _ q209) q996 rfl
                                       have q1015 := @RankCircuits.Cash.L.weaken ℝ _ q479 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1014)
                                       have q1017 := fun (q989 : RankCircuits.Cash.L.D q990 3) => RankCircuits.Cash.L.orClash _ _ _ _ q995 q1015 q989
                                       have q1018 := @RankCircuits.Cash.L.unpackD ℝ q4 q990 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1017)
                                       have q1019 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 624⟩) (⟨1, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q483) rfl
                                       have q1020 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 624⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q813) rfl
                                       have q1021 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 624⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                       have q1022 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1020 q1021 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q1023 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 624⟩ q483
                                       let q1024 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q813
                                       let q1025 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q8
                                       have q1026 := @RankCircuits.Cash.Proof.aj ℝ q4 q1023 (RankCircuits.Cash.Proof.node q1024 q1025)
                                       have q1027 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1019 q1022 q1026
                                       have q1028 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q592
                                       have q1029 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q428 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1030 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q428 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1031 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q592) 1 RankCircuits.Cash.Proof.eps
                                       let q1032 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1031
                                       have q1033 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1030 (@RankCircuits.Cash.Proof.azl ℝ q4 q1032)
                                       have q1034 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q424 q1028 q593 q1029 q1033
                                       have q1035 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1031 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1036 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1030 q1035 q114
                                       have q1037 := RankCircuits.Cash.L.negD _ _ 4 q1036 (RankCircuits.Cash.L.packD _ _ q1034)
                                       have q1038 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q428) rfl
                                       have q1039 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1031) rfl
                                       have q1040 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1038 q1039 (@RankCircuits.Cash.Proof.aj ℝ _ q429 _)
                                       have q1041 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q1040 q1037
                                       have q1042 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q429 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1031)) RankCircuits.Cash.Proof.Kind.eq q1041
                                       have q1043 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 624⟩) (⟨0, 128, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q428) rfl
                                       have q1044 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 624⟩) (⟨64, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1031) rfl
                                       have q1045 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1043 q1044 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q1046 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 624⟩ q428
                                       let q1047 := RankCircuits.Cash.Proof.node q1024 q1046
                                       have q1048 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1024 q1046) (@RankCircuits.Cash.Proof.aj ℝ q4 q1047 q1025)
                                       let q1049 := RankCircuits.Cash.Proof.node q1047 q1025
                                       have q1050 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1048 (@RankCircuits.Cash.Proof.aj ℝ q4 q1023 q1049)
                                       let q1051 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 624⟩ q1031
                                       have q1052 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1023 q1049) q1051
                                       have q1053 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1050 q1052
                                       have q1054 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1018 q1027) (RankCircuits.Cash.Proof.heqMul _ _ _ q1042 q1045) q1053
                                       have q1055 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q921 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1056 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q921 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1057 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q791)
                                       have q1058 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1056 q1057
                                       have q1059 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q923 q788 q320 q1055 q1058
                                       have q1060 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q791 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1061 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q921) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q791) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q921)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q791) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1056 q1060 q114
                                       have q1062 := RankCircuits.Cash.L.negD _ _ 4 q1061 (RankCircuits.Cash.L.packD _ _ q1059)
                                       have q1063 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q921) rfl
                                       have q1064 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q791) rfl
                                       let q1065 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q791
                                       have q1066 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1063 q1064 (@RankCircuits.Cash.Proof.aj ℝ q4 q925 q1065)
                                       have q1067 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q1066 q1062
                                       have q1068 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q925 q1065) RankCircuits.Cash.Proof.Kind.eq q1067
                                       have q1069 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 62499374⟩) (⟨0, 32, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q921) rfl
                                       have q1070 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 62499374⟩) (⟨16, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q791) rfl
                                       let q1071 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 62499374⟩ q921
                                       let q1072 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 62499374⟩ q791
                                       have q1073 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1069 q1070 (@RankCircuits.Cash.Proof.aj ℝ q4 q1071 q1072)
                                       let q1074 := RankCircuits.Cash.Proof.node q1047 q1072
                                       have q1075 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1047 q1072) (@RankCircuits.Cash.Proof.aj ℝ q4 q1074 q1025)
                                       let q1076 := RankCircuits.Cash.Proof.node q1074 q1025
                                       have q1077 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1075 (@RankCircuits.Cash.Proof.aj ℝ q4 q1071 q1076)
                                       let q1078 := RankCircuits.Cash.Proof.node q1071 q1076
                                       have q1079 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1077 (@RankCircuits.Cash.Proof.aj ℝ q4 q1023 q1078)
                                       have q1080 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1023 q1078) q1051
                                       have q1081 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1079 q1080
                                       have q1082 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1054 (RankCircuits.Cash.Proof.heqMul _ _ _ q1068 q1073) q1081
                                       let q1084 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q795 q257) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q515)
                                       have q1085 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q794 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1086 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q794) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q248) q795 q257 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1085 q258 q114
                                       have q1087 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q515)
                                       have q1088 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1086 q1087
                                       have q1089 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q790 q255 q514 q325 (@RankCircuits.Cash.Proof.aj ℝ q4 q795 q257) q1088
                                       have q1090 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q515 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1091 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q794 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1092 := @RankCircuits.Cash.Proof.both ℝ _ q795 q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q794) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q248) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1091 q835 q114
                                       have q1093 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1092 q1090 q114
                                       have q1095 := fun (q1083 : RankCircuits.Cash.L.D q1084 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1089 (RankCircuits.Cash.L.refute _ _ q946) (RankCircuits.Cash.L.negD _ _ _ q1093 q1083)
                                       have q1096 := @RankCircuits.Cash.L.unpackD ℝ q4 q1084 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1095)
                                       have q1097 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 62499374⟩) (⟨8, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q515) rfl
                                       have q1098 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 62499374⟩) (⟨0, 8, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q794) rfl
                                       have q1099 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 62499374⟩) (⟨0, 8, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                                       let q1100 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 62499374⟩ q794
                                       let q1101 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 62499374⟩ q248
                                       have q1102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1098 q1099 (@RankCircuits.Cash.Proof.aj ℝ q4 q1100 q1101)
                                       let q1103 := RankCircuits.Cash.Proof.node q1100 q1101
                                       let q1104 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 62499374⟩ q515
                                       have q1105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1102 q1097 (@RankCircuits.Cash.Proof.aj ℝ q4 q1103 q1104)
                                       let q1107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q633
                                       let q1108 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q586) 1 RankCircuits.Cash.Proof.eps
                                       let q1109 := RankCircuits.Cash.Proof.node q1107 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1108) q206)
                                       have q1110 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q586
                                       let q1111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1108
                                       have q1112 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1113 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q1108) q206 q1111 q9 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1112 q203 q114
                                       have q1114 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1113 (@RankCircuits.Cash.Proof.azr ℝ q4 q1107)
                                       have q1115 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1110 q10 q632 q584 (@RankCircuits.Cash.Proof.aj ℝ q4 q1111 q9) q1114
                                       have q1116 := @RankCircuits.Cash.L.weaken ℝ _ q583 1 3 rfl (RankCircuits.Cash.L.refute _ _ q608)
                                       have q1118 := fun (q1106 : RankCircuits.Cash.L.D q1109 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1115 q1116 q1106
                                       have q1119 := @RankCircuits.Cash.L.unpackD ℝ q4 q1109 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1118)
                                       have q1120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 624⟩) (⟨32, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q633) rfl
                                       have q1121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1108) (@Eq.refl Bool true)
                                       have q1122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                       let q1123 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q1108
                                       let q1124 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q8
                                       have q1125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1121 q1122 (@RankCircuits.Cash.Proof.aj ℝ q4 q1123 q1124)
                                       let q1126 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 624⟩ q633
                                       have q1127 := @RankCircuits.Cash.Proof.aj ℝ q4 q1126 (RankCircuits.Cash.Proof.node q1123 q1124)
                                       have q1128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1120 q1125 q1127
                                       let q1129 := RankCircuits.Cash.Proof.node q1104 q1123
                                       have q1130 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1104 q1123) (@RankCircuits.Cash.Proof.aj ℝ q4 q1129 q1124)
                                       let q1131 := RankCircuits.Cash.Proof.node q1129 q1124
                                       have q1132 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1130 (@RankCircuits.Cash.Proof.aj ℝ q4 q1103 q1131)
                                       have q1133 := @RankCircuits.Cash.Proof.aj ℝ q4 q1126 (RankCircuits.Cash.Proof.node q1103 q1131)
                                       have q1134 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1132 q1133
                                       have q1135 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1096 q1105) (RankCircuits.Cash.Proof.heqMul _ _ _ q1119 q1128) q1134
                                       have q1136 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1137 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1138 := @RankCircuits.Cash.Proof.left1 ℝ _ q437 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8) RankCircuits.Cash.Proof.z q437 q1137
                                         (@RankCircuits.Cash.Proof.azr ℝ q4 q437)
                                       have q1139 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q10 q422 q596 q1136 q1138
                                       have q1140 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1139)
                                       have q1141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 624⟩) (⟨256, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q425) rfl
                                       have q1142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 624⟩) (⟨0, 512, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                       let q1143 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 624⟩ q425
                                       have q1144 := @RankCircuits.Cash.Proof.aj ℝ q4 q1143 (RankCircuits.Cash.Proof.leaf ⟨0, 512, 624⟩ q8)
                                       have q1145 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1141 q1142 q1144
                                       have q1146 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 32, 624⟩) (⟨0, 512, 624⟩) (⟨0, 544, 624⟩) rfl
                                       let q1147 := RankCircuits.Cash.Proof.leaf ⟨0, 544, 624⟩ q8
                                       have q1148 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1146 (@RankCircuits.Cash.Proof.aj ℝ q4 q1129 q1147)
                                       let q1149 := RankCircuits.Cash.Proof.node q1129 q1147
                                       have q1150 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1148 (@RankCircuits.Cash.Proof.aj ℝ q4 q1103 q1149)
                                       have q1151 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1143 q1126) (RankCircuits.Cash.Proof.node q1103 q1149)
                                       have q1152 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1126 q1143) q1150 q1151
                                       have q1153 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1135 (RankCircuits.Cash.Proof.heqMul _ _ _ q1140 q1145) q1152
                                       have q1154 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 1, 624⟩) (⟨0, 544, 624⟩) (⟨0, 109, 124⟩) rfl
                                       let q1155 := RankCircuits.Cash.Proof.leaf ⟨0, 109, 124⟩ q8
                                       have q1156 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1154 (@RankCircuits.Cash.Proof.aj ℝ q4 q1129 q1155)
                                       let q1157 := RankCircuits.Cash.Proof.node q1129 q1155
                                       have q1158 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1156 (@RankCircuits.Cash.Proof.aj ℝ q4 q1074 q1157)
                                       let q1159 := RankCircuits.Cash.Proof.node q1103 q1071
                                       let q1160 := RankCircuits.Cash.Proof.node q1074 q1157
                                       have q1161 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1071 q1103) q1158 (@RankCircuits.Cash.Proof.aj ℝ q4 q1159 q1160)
                                       let q1162 := RankCircuits.Cash.Proof.node q1143 q1023
                                       have q1163 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1023 q1143) (@RankCircuits.Cash.Proof.aj ℝ q4 q1162 q1126)
                                       let q1164 := RankCircuits.Cash.Proof.node q1162 q1126
                                       let q1165 := RankCircuits.Cash.Proof.node q1159 q1160
                                       have q1166 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1163 q1161 (@RankCircuits.Cash.Proof.aj ℝ q4 q1164 q1165)
                                       have q1167 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1164 q1165) q1051
                                       have q1168 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1166 q1167
                                       have q1169 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1082 q1153 q1168
                                       have q1170 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q794 (⟨8, 0, 62499374⟩) (⟨0, 8, 62499374⟩) rfl
                                       have q1171 := @RankCircuits.Cash.Proof.left0 ℝ _ q801 q829 q1100 RankCircuits.Cash.Proof.z q829 q1170 (@RankCircuits.Cash.Proof.azl ℝ q4 q829)
                                       let q1172 := RankCircuits.Cash.Proof.node q784 q829
                                       have q1173 := @RankCircuits.Cash.Proof.left1 ℝ _ q784 (RankCircuits.Cash.Proof.node q801 q829) q1100 q829 q1172 q1171 (@RankCircuits.Cash.Proof.aj ℝ q4 q784 q829)
                                       have q1174 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 511, 999989999⟩) (⟨0, 8, 62499374⟩) (⟨0, 71, 111109999⟩) rfl
                                       let q1175 := RankCircuits.Cash.Proof.leaf ⟨0, 71, 111109999⟩ q248
                                       have q1176 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1174 (@RankCircuits.Cash.Proof.aj ℝ q4 q1175 q893)
                                       let q1177 := RankCircuits.Cash.Proof.node q1175 q893
                                       have q1178 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1176 (@RankCircuits.Cash.Proof.aj ℝ q4 q1177 q889)
                                       let q1179 := RankCircuits.Cash.Proof.node q1177 q889
                                       have q1180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1173 q1178 (@RankCircuits.Cash.Proof.aj ℝ q4 q1172 q1179)
                                       let q1181 := RankCircuits.Cash.Proof.node q1172 q1179
                                       have q1182 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1180 (@RankCircuits.Cash.Proof.aj ℝ q4 q907 q1181)
                                       have q1183 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q921 (⟨32, 0, 62499374⟩) (⟨0, 32, 62499374⟩) rfl
                                       have q1184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1182 q1183 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                                       have q1185 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q813 (⟨1, 0, 624⟩) (⟨0, 1, 624⟩) rfl
                                       have q1186 := @RankCircuits.Cash.Proof.right0 ℝ _ q1024 q1046 q830 RankCircuits.Cash.Proof.z q1046 q1185 (@RankCircuits.Cash.Proof.azl ℝ q4 q1046)
                                       have q1187 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q791 (⟨0, 16, 62499374⟩) (⟨16, 0, 62499374⟩) rfl
                                       have q1188 := @RankCircuits.Cash.Proof.both ℝ _ q830 q802 q1047 q1072 q1046 RankCircuits.Cash.Proof.z q1046 q1186 q1187 (@RankCircuits.Cash.Proof.azr ℝ q4 q1046)
                                       have q1189 := @RankCircuits.Cash.Proof.right0 ℝ _ q1074 q1157 q896 q1046 (RankCircuits.Cash.Proof.node q1046 q1157) q1188 (@RankCircuits.Cash.Proof.aj ℝ q4 q1046 q1157)
                                       have q1190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1184 q1189 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q1191 := RankCircuits.Cash.Proof.node q1126 q966
                                       have q1192 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q966 q1126) (@RankCircuits.Cash.Proof.aj ℝ q4 q888 q1191)
                                       let q1193 := RankCircuits.Cash.Proof.node q888 q1191
                                       have q1194 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1192 (@RankCircuits.Cash.Proof.aj ℝ q4 q1162 q1193)
                                       let q1195 := RankCircuits.Cash.Proof.node q1162 q1193
                                       let q1196 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q907 q1181) (RankCircuits.Cash.Proof.node q1046 q1157)
                                       have q1197 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1194 q1190 (@RankCircuits.Cash.Proof.aj ℝ q4 q1195 q1196)
                                       let q1198 := RankCircuits.Cash.Proof.node q1051 q902
                                       have q1199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q902 q1051) (@RankCircuits.Cash.Proof.aj ℝ q4 q913 q1198)
                                       have q1200 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1195 q1196) (RankCircuits.Cash.Proof.node q913 q1198)
                                       have q1201 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1197 q1199 q1200
                                       have q1202 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q988 q1169 q1201
                                       have q1203 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q541 (⟨256, 0, 62499374⟩) (⟨0, 256, 62499374⟩) rfl
                                       have q1204 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q633 (⟨0, 32, 624⟩) (⟨32, 0, 624⟩) rfl
                                       have q1205 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q659 (⟨32, 0, 62499374⟩) (⟨0, 32, 62499374⟩) rfl
                                       have q1206 := @RankCircuits.Cash.Proof.both ℝ _ q641 q666 q1126 q966 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1204 q1205 q114
                                       have q1207 := @RankCircuits.Cash.Proof.both ℝ _ q548 q673 q888 q1191 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1203 q1206 q114
                                       have q1208 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q425 (⟨0, 256, 624⟩) (⟨256, 0, 624⟩) rfl
                                       have q1209 := @RankCircuits.Cash.Proof.left1 ℝ _ q416 q444 q1143 RankCircuits.Cash.Proof.z q416 q1208 (@RankCircuits.Cash.Proof.azr ℝ q4 q416)
                                       have q1210 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q483 (⟨0, 1, 624⟩) (⟨1, 0, 624⟩) rfl
                                       have q1211 := @RankCircuits.Cash.Proof.left1 ℝ _ q473 q502 q1023 RankCircuits.Cash.Proof.z q473 q1210 (@RankCircuits.Cash.Proof.azr ℝ q4 q473)
                                       let q1212 := RankCircuits.Cash.Proof.node q416 q473
                                       have q1213 := @RankCircuits.Cash.Proof.both ℝ _ q676 q697 q1143 q1023 q416 q473 q1212 q1209 q1211 (@RankCircuits.Cash.Proof.aj ℝ q4 q416 q473)
                                       have q1214 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1213 q1207 (@RankCircuits.Cash.Proof.azr ℝ q4 q1212)
                                       have q1215 := @RankCircuits.Cash.Proof.left1 ℝ _ q702 q703 q1195 q1212 (RankCircuits.Cash.Proof.node q702 q1212) q1214 (@RankCircuits.Cash.Proof.aj ℝ q4 q702 q1212)
                                       have q1216 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q486 (⟨1, 0, 1249⟩) (⟨0, 1, 1249⟩) rfl
                                       have q1217 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1216 (@RankCircuits.Cash.Proof.azl ℝ q4 q829)
                                       have q1218 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q229 (⟨0, 128, 62499374⟩) (⟨128, 0, 62499374⟩) rfl
                                       have q1219 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 1366, 20833124⟩) (⟨0, 71, 111109999⟩) (⟨0, 22069, 333329999⟩) rfl
                                       have q1220 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q569 (⟨16, 0, 624⟩) (⟨0, 16, 624⟩) rfl
                                       have q1221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1219 q1220 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                                       let q1222 := RankCircuits.Cash.Proof.leaf ⟨0, 22069, 333329999⟩ q248
                                       have q1223 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1221 q1218 (@RankCircuits.Cash.Proof.azr ℝ q4 q1222)
                                       have q1224 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1217 q1223 (@RankCircuits.Cash.Proof.aj ℝ q4 q829 q1222)
                                       let q1225 := RankCircuits.Cash.Proof.node q829 q1222
                                       have q1226 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1224 (@RankCircuits.Cash.Proof.aj ℝ q4 q907 q1225)
                                       have q1227 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q428 (⟨128, 0, 624⟩) (⟨0, 128, 624⟩) rfl
                                       have q1228 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q515 (⟨0, 8, 62499374⟩) (⟨8, 0, 62499374⟩) rfl
                                       have q1229 := @RankCircuits.Cash.Proof.right0 ℝ _ q1104 q1123 q524 RankCircuits.Cash.Proof.z q1123 q1228 (@RankCircuits.Cash.Proof.azl ℝ q4 q1123)
                                       have q1230 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 16, 624⟩) (⟨0, 109, 124⟩) (⟨0, 561, 624⟩) rfl
                                       let q1231 := RankCircuits.Cash.Proof.leaf ⟨0, 561, 624⟩ q8
                                       have q1232 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1229 q1230 (@RankCircuits.Cash.Proof.aj ℝ q4 q1123 q1231)
                                       let q1233 := RankCircuits.Cash.Proof.node q1123 q1231
                                       have q1234 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1227 q1232 (@RankCircuits.Cash.Proof.azl ℝ q4 q1233)
                                       have q1235 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1226 q1234 (@RankCircuits.Cash.Proof.aj ℝ _ _ q1233)
                                       have q1236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1215 q1235 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q1237 := RankCircuits.Cash.Proof.node q902 q690
                                       have q1238 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q690 q902) (@RankCircuits.Cash.Proof.aj ℝ q4 q1051 q1237)
                                       let q1239 := RankCircuits.Cash.Proof.node q913 q562
                                       let q1240 := RankCircuits.Cash.Proof.node q1051 q1237
                                       have q1241 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q562 q913) q1238 (@RankCircuits.Cash.Proof.aj ℝ q4 q1239 q1240)
                                       have q1242 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q702 q1212) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q907 q1225) q1233))
                                         (RankCircuits.Cash.Proof.node q1239 q1240)
                                       have q1243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1236 q1241 q1242
                                       have q1244 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q717 q1202 q1243
                                       have q1245 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1002
                                       have q1246 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q856 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1247 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q856 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1248 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1002) 1 RankCircuits.Cash.Proof.eps
                                       have q1249 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1248)
                                       have q1250 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1247 q1249
                                       have q1251 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q854 q1245 q1003 q1246 q1250
                                       have q1252 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1253 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q856) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1248) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q856)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1248) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1247 q1252 q114
                                       have q1254 := RankCircuits.Cash.L.negD _ _ 4 q1253 (RankCircuits.Cash.L.packD _ _ q1251)
                                       have q1255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q856) rfl
                                       have q1256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1248) (@Eq.refl Bool true)
                                       let q1257 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1248
                                       have q1258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1255 q1256 (@RankCircuits.Cash.Proof.aj ℝ q4 q857 q1257)
                                       have q1259 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q1258 q1254
                                       have q1260 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q857 q1257) RankCircuits.Cash.Proof.Kind.eq q1259
                                       have q1261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 624⟩) (⟨0, 8, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q856) rfl
                                       have q1262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 624⟩) (⟨4, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1248) rfl
                                       let q1263 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 624⟩ q856
                                       have q1264 := @RankCircuits.Cash.Proof.aj ℝ q4 q1263 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 624⟩ q1248)
                                       have q1265 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1261 q1262 q1264
                                       have q1266 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q466 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1267 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q466 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1268 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q749)
                                       have q1269 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1267 q1268
                                       have q1270 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q462 q747 q279 q1266 q1269
                                       have q1271 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q749 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1272 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q466) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q749) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q466)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q749) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1267 q1271 q114
                                       have q1273 := RankCircuits.Cash.L.negD _ _ 4 q1272 (RankCircuits.Cash.L.packD _ _ q1270)
                                       have q1274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q466) rfl
                                       have q1275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q749) rfl
                                       let q1276 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q749
                                       have q1277 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1274 q1275 (@RankCircuits.Cash.Proof.aj ℝ q4 q467 q1276)
                                       have q1278 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q1277 q1273
                                       have q1279 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q467 q1276) RankCircuits.Cash.Proof.Kind.eq q1278
                                       have q1280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 249997499⟩) (⟨0, 1, 249997499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q466) rfl
                                       have q1281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 249997499⟩) (⟨1, 0, 499994999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q749) rfl
                                       let q1282 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 249997499⟩ q466
                                       let q1283 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499994999⟩ q749
                                       have q1284 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1280 q1281 (@RankCircuits.Cash.Proof.aj ℝ q4 q1282 q1283)
                                       let q1286 := RankCircuits.Cash.Proof.node q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q728)
                                       have q1287 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q933 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1288 := @RankCircuits.Cash.Proof.left1 ℝ _ q723 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q933) q934 RankCircuits.Cash.Proof.z q723 q1287 (@RankCircuits.Cash.Proof.azr ℝ q4 q723)
                                       have q1291 := RankCircuits.Cash.Proof.preB q5 _ _ _ 2500 2500 q26
                                       have q1292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1291 rfl
                                       have q1296 := fun (q1294 : RankCircuits.Cash.L.D q481 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q478 _ _ _ (RankCircuits.Cash.L.refute _ _ q1014) (RankCircuits.Cash.L.refute _ _ q1014) q1294 rfl
                                       have q1298 := fun (q1293 : RankCircuits.Cash.L.D q766 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q764 _ _ _ (RankCircuits.Cash.L.refute _ _ q1296) (RankCircuits.Cash.L.refute _ _ q1296) q1293 rfl
                                       have q1300 := fun (q1290 : RankCircuits.Cash.L.D q720 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1292 _ _ _ (RankCircuits.Cash.L.refute _ _ q1298)
                                         (RankCircuits.Cash.L.refute _ _ q1298) q1290 rfl
                                       have q1302 := fun (q1289 : RankCircuits.Cash.L.D q723 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q719 _ _ _ (RankCircuits.Cash.L.refute _ _ q1300) (RankCircuits.Cash.L.refute _ _ q1300) q1289 rfl
                                       have q1303 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5)
                                       have q1304 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1303 q596
                                       have q1305 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1304 q420
                                       have q1306 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1305 q593
                                       have q1307 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1306 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q590
                                       have q1308 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1307 q587
                                       have q1309 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1308 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q584
                                       have q1310 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1309 q581
                                       have q1311 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1310 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q573
                                       have q1312 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1311 q851
                                       have q1313 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1312 q1003
                                       have q1314 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1313 q1000
                                       have q1315 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1314 q805
                                       have q1316 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1315 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q991
                                       have q1317 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1316 q478
                                       have q1318 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1317 q764
                                       have q1319 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1318 q1292
                                       have q1320 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1319 q719
                                       have q1321 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q722 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1322 := RankCircuits.Cash.Proof.normNeg _ _ _ q1320 q1321
                                       have q1323 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q1322 (@RankCircuits.Cash.Proof.ajs ℝ _ q934 _)
                                       have q1324 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1323 (Stage.gap_A p)
                                       have q1325 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q722 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1326 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q933 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1325 q1326 q114
                                       have q1328 := RankCircuits.Cash.L.negD _ _ 5 q1327 (RankCircuits.Cash.L.packD _ _ q1324)
                                       have q1329 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q258 q729
                                       have q1330 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q728 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1331 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q835 q1330 q114
                                       have q1333 := fun (q1285 : RankCircuits.Cash.L.D q1286 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q724 q255 q1288 q1329 _ _ 6 1 (RankCircuits.Cash.L.refute _ _ q1302)
                                         (@RankCircuits.Cash.L.topD ℝ q4 q934) q1328 (RankCircuits.Cash.L.negD _ _ _ q1331 q1285) (@Eq.refl Bool true)
                                       have q1334 := @RankCircuits.Cash.L.unpackD ℝ q4 q1286 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q1333)
                                       have q1335 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 9999⟩) rfl
                                       have q1336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                                       have q1337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q728) rfl
                                       have q1338 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1336 q1337 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q1339 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1334 q1335 q1338
                                       have q1340 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1279 q1284) q1339 (@RankCircuits.Cash.Proof.both ℝ _ q1282 q1283 _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q1282 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1283 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q1341 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1260 q1265) q1340 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.left0 ℝ _ q1263 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1263 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q1342 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1248 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1343 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1248 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1344 := @RankCircuits.Cash.Proof.left1 ℝ _ q822 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1248) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1248) RankCircuits.Cash.Proof.z q822 q1343
                                         (@RankCircuits.Cash.Proof.azr ℝ q4 q822)
                                       have q1345 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1245 q807 q1000 q1342 q1344
                                       have q1346 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1345)
                                       have q1347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 624⟩) (⟨2, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q810) rfl
                                       have q1348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 624⟩) (⟨0, 4, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1248) rfl
                                       let q1349 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 624⟩ q810
                                       have q1350 := @RankCircuits.Cash.Proof.aj ℝ q4 q1349 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 624⟩ q1248)
                                       have q1351 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1347 q1348 q1350
                                       let q1352 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3 RankCircuits.Cash.Proof.eps)
                                       have q1353 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1352
                                       let q1354 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 6 RankCircuits.Cash.Proof.eps)
                                       have q1355 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q1354
                                       let q1356 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1352) 1 RankCircuits.Cash.Proof.eps
                                       have q1357 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1356 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1358 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1356 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1359 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1354) 1 RankCircuits.Cash.Proof.eps
                                       let q1360 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1359
                                       have q1361 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1358 (@RankCircuits.Cash.Proof.azr ℝ q4 q1360)
                                       have q1362 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1353 q1355 q304 q1357 q1361
                                       have q1363 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1362)
                                       have q1364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 62499374⟩) (⟨1024, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1359) (@Eq.refl Bool true)
                                       have q1365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 62499374⟩) (⟨0, 2048, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1356) (@Eq.refl Bool true)
                                       let q1366 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 62499374⟩ q1359
                                       let q1367 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 62499374⟩ q1356
                                       have q1368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1364 q1365 (@RankCircuits.Cash.Proof.aj ℝ q4 q1366 q1367)
                                       have q1369 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1346 q1351) (RankCircuits.Cash.Proof.heqMul _ _ _ q1363 q1368)
                                         (@RankCircuits.Cash.Proof.left1 ℝ _ q1349 _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q1366 q1367 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1366) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1367))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q1349 _))
                                       have q1370 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q244 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1371 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q244 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1372 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q552)
                                       have q1373 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1371 q1372
                                       have q1374 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q251 q551 q265 q1370 q1373
                                       have q1375 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q552 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1376 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q244) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q552) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q244)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q552) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1371 q1375 q114
                                       have q1377 := RankCircuits.Cash.L.negD _ _ 4 q1376 (RankCircuits.Cash.L.packD _ _ q1374)
                                       have q1378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q244) rfl
                                       have q1379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q552) rfl
                                       let q1380 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q552
                                       have q1381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1378 q1379 (@RankCircuits.Cash.Proof.aj ℝ q4 q245 q1380)
                                       have q1382 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q1381 q1377
                                       have q1383 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q245 q1380) RankCircuits.Cash.Proof.Kind.eq q1382
                                       have q1384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 62499374⟩) (⟨0, 2, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q244) rfl
                                       have q1385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 62499374⟩) (⟨1, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q552) rfl
                                       let q1386 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 62499374⟩ q244
                                       let q1387 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 62499374⟩ q552
                                       have q1388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1384 q1385 (@RankCircuits.Cash.Proof.aj ℝ q4 q1386 q1387)
                                       have q1389 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q287))
                                       have q1390 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q752 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1391 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Real.log q287) q753 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q752) q748 q1390
                                       have q1392 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q752) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q358)
                                       have q1393 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1391 (RankCircuits.Cash.Proof.normNeg _ _ _ q340 q363) q1392
                                       have q1394 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1393 q1389
                                       have q1395 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q752 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1396 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q752) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q358) q753 q365 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1395 q359 q114
                                       have q1397 := RankCircuits.Cash.L.negD _ _ 4 q1396 (RankCircuits.Cash.L.packD _ _ q1394)
                                       have q1398 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q753 q365) RankCircuits.Cash.Proof.Kind.eq q1397
                                       have q1399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 999989999⟩) (⟨0, 1, 999989999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q752) rfl
                                       have q1400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 999989999⟩) (⟨0, 1, 999989999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q358) (@Eq.refl Bool true)
                                       let q1401 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999989999⟩ q752
                                       let q1402 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999989999⟩ q358
                                       have q1403 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1399 q1400 (@RankCircuits.Cash.Proof.aj ℝ q4 q1401 q1402)
                                       have q1404 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1383 q1388) (RankCircuits.Cash.Proof.heqMul _ _ _ q1398 q1403)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q1386 q1387 q1401 q1402 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1386 q1401) (@RankCircuits.Cash.Proof.aj ℝ _ q1387 q1402) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q1405 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1369 q1404 (@RankCircuits.Cash.Proof.both ℝ _ q1349 _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ q1386 q1401 q1349 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1349 q1401) (@RankCircuits.Cash.Proof.aj ℝ _ q1386 _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q1367 _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1367)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q1406 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1248 (⟨4, 0, 624⟩) (⟨0, 4, 624⟩) rfl
                                       have q1407 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 4, 624⟩ q1248) q1366 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 624⟩ q1248) RankCircuits.Cash.Proof.z q1366 q1406
                                         (@RankCircuits.Cash.Proof.azl ℝ q4 q1366)
                                       let q1408 := RankCircuits.Cash.Proof.node q1387 q1402
                                       have q1409 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1407 (@RankCircuits.Cash.Proof.aj ℝ q4 q1366 q1408)
                                       let q1410 := RankCircuits.Cash.Proof.node q1263 (RankCircuits.Cash.Proof.node q1283 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 9999⟩ q728))
                                       let q1411 := RankCircuits.Cash.Proof.node q1366 q1408
                                       have q1412 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1409 (@RankCircuits.Cash.Proof.aj ℝ q4 q1410 q1411)
                                       let q1413 := RankCircuits.Cash.Proof.node q1410 q1411
                                       have q1414 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1412 (@RankCircuits.Cash.Proof.aj ℝ q4 q1413 q1367)
                                       have q1415 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9999⟩ q248) q1349
                                       let q1416 := RankCircuits.Cash.Proof.node q1349 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9999⟩ q248)
                                       have q1417 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1415 (@RankCircuits.Cash.Proof.aj ℝ q4 q1401 q1416)
                                       let q1418 := RankCircuits.Cash.Proof.node q1386 q1282
                                       let q1419 := RankCircuits.Cash.Proof.node q1401 q1416
                                       have q1420 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1282 q1386) q1417 (@RankCircuits.Cash.Proof.aj ℝ q4 q1418 q1419)
                                       have q1421 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1418 q1419) (RankCircuits.Cash.Proof.node q1413 q1367)
                                       have q1422 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1420 q1414 q1421
                                       have q1423 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1341 q1405 q1422
                                       let q1425 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q410 q257) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1356)
                                       have q1426 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q409 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1427 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q409) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q248) q410 q257 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1426 q258 q114
                                       have q1428 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1356)
                                       have q1429 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1427 q1428
                                       have q1430 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q406 q255 q1353 q302 (@RankCircuits.Cash.Proof.aj ℝ q4 q410 q257) q1429
                                       have q1433 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q304)
                                       have q1435 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q306)
                                       have q1437 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q308)
                                       have q1439 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q310)
                                       have q1444 := fun (q1442 : RankCircuits.Cash.L.D q654 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q317 _ _ _ q1442 (@RankCircuits.Cash.L.topD ℝ q4 q934) (RankCircuits.Cash.L.refute _ _ q954) rfl
                                       have q1445 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q315)
                                       have q1446 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1444) q1445
                                       have q1448 := fun (q1441 : RankCircuits.Cash.L.D q652 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q315 _ _ _ q1441 (@RankCircuits.Cash.L.topD ℝ q4 q652) q1446 rfl
                                       have q1450 := fun (q1440 : RankCircuits.Cash.L.D q226 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q313 _ _ _ q1440 (@RankCircuits.Cash.L.topD ℝ q4 q934) (RankCircuits.Cash.L.refute _ _ q1448) rfl
                                       have q1451 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q228)
                                       have q1452 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1450) q1451
                                       have q1454 := fun (q1438 : RankCircuits.Cash.L.D q224 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q228 _ 5 _ q1438 q1439 q1452 rfl
                                       have q1456 := fun (q1436 : RankCircuits.Cash.L.D q536 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q310 _ 5 _ q1436 q1437 (RankCircuits.Cash.L.refute _ _ q1454) rfl
                                       have q1458 := fun (q1434 : RankCircuits.Cash.L.D q534 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q308 _ 5 _ q1434 q1435 (RankCircuits.Cash.L.refute _ _ q1456) rfl
                                       have q1460 := fun (q1432 : RankCircuits.Cash.L.D q1354 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q306 _ 5 _ q1432 q1433 (RankCircuits.Cash.L.refute _ _ q1458) rfl
                                       have q1462 := fun (q1431 : RankCircuits.Cash.L.D q1352 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q304 _ _ _ q1431 (@RankCircuits.Cash.L.topD ℝ q4 q1352)
                                         (RankCircuits.Cash.L.refute _ _ q1460) rfl
                                       have q1463 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1356 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1464 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q409 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1465 := @RankCircuits.Cash.Proof.both ℝ _ q410 q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q409) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q248) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1464 q835 q114
                                       have q1466 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1465 q1463 q114
                                       have q1468 := fun (q1424 : RankCircuits.Cash.L.D q1425 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1430 (RankCircuits.Cash.L.refute _ _ q1462) (RankCircuits.Cash.L.negD _ _ _ q1466 q1424)
                                       have q1469 := @RankCircuits.Cash.L.unpackD ℝ q4 q1425 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1468)
                                       have q1470 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2048, 62499374⟩) (⟨2048, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1356) rfl
                                       have q1471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 62499374⟩) (⟨0, 2048, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q409) rfl
                                       have q1472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 62499374⟩) (⟨0, 2048, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                                       let q1473 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 62499374⟩ q409
                                       let q1474 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 62499374⟩ q248
                                       have q1475 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1471 q1472 (@RankCircuits.Cash.Proof.aj ℝ q4 q1473 q1474)
                                       let q1476 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 62499374⟩ q1356
                                       have q1477 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1473 q1474) q1476
                                       have q1478 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1475 q1470 q1477
                                       let q1480 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q589) 1 RankCircuits.Cash.Proof.eps
                                       let q1481 := RankCircuits.Cash.Proof.node q9 (RankCircuits.Cash.Proof.node q1032 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1480))
                                       have q1482 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q589
                                       have q1483 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1031 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1484 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1480)
                                       have q1485 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1483 q1484
                                       have q1486 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q203 q1485 q1484
                                       have q1487 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1028 q10 q1482 q590 (@RankCircuits.Cash.Proof.ajs ℝ q4 q1032 q9) q1486
                                       have q1488 := @RankCircuits.Cash.L.weaken ℝ _ q589 1 3 rfl (RankCircuits.Cash.L.refute _ _ q604)
                                       have q1489 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1480 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1490 := @RankCircuits.Cash.Proof.both ℝ _ q1032 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1480) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1031) (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ q1480) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1035 q1489 q114
                                       have q1491 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q616 q1490 q114
                                       have q1493 := fun (q1479 : RankCircuits.Cash.L.D q1481 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1487 q1488 (RankCircuits.Cash.L.negD _ _ _ q1491 q1479)
                                       have q1494 := @RankCircuits.Cash.L.unpackD ℝ q4 q1481 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1493)
                                       have q1495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                       have q1496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1031) rfl
                                       have q1497 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 624⟩) (⟨64, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1480) (@Eq.refl Bool true)
                                       let q1498 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q1031
                                       let q1499 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 624⟩ q1480
                                       have q1500 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1496 q1497 (@RankCircuits.Cash.Proof.aj ℝ q4 q1498 q1499)
                                       let q1501 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q8
                                       have q1502 := @RankCircuits.Cash.Proof.aj ℝ q4 q1501 (RankCircuits.Cash.Proof.node q1498 q1499)
                                       have q1503 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1495 q1500 q1502
                                       have q1504 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1480 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1505 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1480 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1506 := @RankCircuits.Cash.Proof.left1 ℝ _ q1111 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1480) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1480) RankCircuits.Cash.Proof.z q1111 q1505
                                         (@RankCircuits.Cash.Proof.azr ℝ q4 q1111)
                                       have q1507 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1482 q1110 q587 q1504 q1506
                                       have q1508 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1507)
                                       have q1509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 624⟩) (⟨32, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1108) rfl
                                       have q1510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1480) rfl
                                       let q1511 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 624⟩ q1108
                                       have q1512 := @RankCircuits.Cash.Proof.aj ℝ q4 q1511 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q1480)
                                       have q1513 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1509 q1510 q1512
                                       have q1514 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1494 q1503) (RankCircuits.Cash.Proof.heqMul _ _ _ q1508 q1513)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q1501 _ q1511 _ _ q1498 _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1501 q1511) (@RankCircuits.Cash.Proof.left1 ℝ _ q1498 q1499 _ _ q1498
                                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1480 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q1498)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1498))
                                       have q1515 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1469 q1478) q1514 (@RankCircuits.Cash.Proof.both ℝ _ _ q1476 _ q1498 _ _ _
                                         (@RankCircuits.Cash.Proof.left1 ℝ _ q1473 q1474 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1474 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1473 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1476 q1498)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q1516 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q838 q364 q114
                                       have q1518 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q843 (@RankCircuits.Cash.Proof.azl ℝ q4 q361)
                                       let q1520 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                       have q1521 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q4 p.L)
                                       have q1527 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q1326
                                       have q1528 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q933)
                                       have q1529 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q1527 q1528
                                       have q1532 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q719)
                                       have q1534 := fun (q1531 : RankCircuits.Cash.L.D q934 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q724 q255 q1288 q1329 5 _ 6 7 q1532 q1531 q1328
                                         (@RankCircuits.Cash.L.negD ℝ _ q1286 _ 7 q1331 (@RankCircuits.Cash.L.topD ℝ _ q1286)) rfl
                                       have q1538 := fun (q1536 : RankCircuits.Cash.L.D q405 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q302 _ _ _ q1536 (@RankCircuits.Cash.L.topD ℝ q4 q934) (RankCircuits.Cash.L.refute _ _ q1462) rfl
                                       have q1539 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q300)
                                       have q1540 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1538) q1539
                                       have q1542 := fun (q1535 : RankCircuits.Cash.L.D q934 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q300 _ _ _ q1535 (@RankCircuits.Cash.L.topD ℝ q4 q934) q1540 rfl
                                       have q1543 := RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q1534) (RankCircuits.Cash.L.refute _ _ q1542)
                                       have q1544 := @RankCircuits.Cash.L.weaken ℝ _ q934 1 5 rfl q1543
                                       have q1546 := fun (q1526 : p.L < 0) => have q1530 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q1529 q1526 :); have q1545 := (RankCircuits.Cash.L.intersect _ 1 6
                                         (RankCircuits.Cash.L.packD _ _ q1530) (RankCircuits.Cash.L.negD _ _ _ q1326 q1544) :); (RankCircuits.Cash.L.botD _ q1545 :)
                                       have q1547 := fun (q1519 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1520) 2) => have q1525 := (fun (q1522 : 0 ≤ p.L⁻¹) =>
                                         have q1523 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ _ _ q934 _
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q376 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q1522 :);
                                         have q1524 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q1523) q1519 :); (RankCircuits.Cash.L.botD _ q1524 :) :); (Or.elim q1521 q1525 q1546 :)
                                       have q1549 := And.left (And.right (RankCircuits.Cash.L.Rules.inv p.L))
                                       have q1551 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q1527 q1528
                                       have q1553 := RankCircuits.Cash.L.negD _ _ _ q1326 (RankCircuits.Cash.L.refute _ _ q1542)
                                       have q1555 := fun (q1550 : p.L = 0) => have q1552 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1551 q1550 :); have q1554 := (RankCircuits.Cash.L.intersect _ 4 3
                                         (RankCircuits.Cash.L.packD _ _ q1552) q1553 :); (RankCircuits.Cash.L.botD _ q1554 :)
                                       have q1558 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1520 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1559 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q1558
                                       have q1560 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1520)
                                       have q1561 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q1559 q1560
                                       have q1571 := fun (q1548 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1520) 4) => have q1564 := (fun (q1557 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q2 0) =>
                                         have q1562 := (RankCircuits.Cash.Proof.certify _ _ _ _ q1561 q1557 :); have q1563 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q1562)
                                         (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 q1558 (@RankCircuits.Cash.L.weaken ℝ _ _ 4 5 (@Eq.refl Bool true) q1548)) :); (RankCircuits.Cash.L.botD _ q1563 :) :); have q1568 := (fun
                                         (q1565 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 0 q2) => have q1566 := (RankCircuits.Cash.L.packD _ _ (@RankCircuits.Cash.Proof.certify ℝ _ _ _ q2 _
                                         (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q114)
                                         (@RankCircuits.Cash.Proof.azr ℝ _ _)) q1565) :); have q1567 := (RankCircuits.Cash.L.intersect _ 1 _ q1566 (@RankCircuits.Cash.L.weaken ℝ _ _ 4 6 (@Eq.refl Bool true) q1548) :);
                                         (RankCircuits.Cash.L.botD _ q1567 :) :); have q1570 := (fun (q1556 : q2 ≠ 0) => @Or.elim (RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q2 0)
                                         (RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt 0 q2) _ (RankCircuits.Cash.Proof.neCases _ _ _ q1556) q1564 q1568 :); (Or.elim q1549 q1555 q1570 :)
                                       have q1572 := RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q1547) (RankCircuits.Cash.L.refute _ _ q1571)
                                       have q1574 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q836
                                       have q1575 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1520 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1576 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1575 (@RankCircuits.Cash.Proof.azr ℝ q4 q354)
                                       have q1581 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999989999⟩) rfl
                                       have q1582 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999989999⟩) (⟨0, 1, 999989999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q837) rfl
                                       have q1583 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999989999⟩) (⟨1, 0, 999989999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q360) rfl
                                       have q1584 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1582 q1583 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q1586 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q769 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1587 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q769 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1588 := @RankCircuits.Cash.Proof.left1 ℝ _ q737 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q769) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q769) RankCircuits.Cash.Proof.z q737 q1587
                                         (@RankCircuits.Cash.Proof.azr ℝ q4 q737)
                                       have q1589 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q767 q721 q1292 q1586 q1588
                                       have q1590 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1589)
                                       have q1591 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4999⟩) (⟨1, 0, 4999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q725) rfl
                                       have q1592 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 4999⟩) (⟨0, 1, 2499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q769) rfl
                                       let q1593 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 4999⟩ q725
                                       let q1594 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 2499⟩ q769
                                       have q1595 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1591 q1592 (@RankCircuits.Cash.Proof.aj ℝ q4 q1593 q1594)
                                       have q1598 := fun (q1596 : RankCircuits.Cash.L.D q368 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q355 (RankCircuits.Cash.L.linkGiven _ _ _ q339 q340) q357 q362 1 _ 6 1
                                         (RankCircuits.Cash.L.packD _ _ q341) (@RankCircuits.Cash.L.topD ℝ q4 q298) q353 (@RankCircuits.Cash.L.negD ℝ _ q368 _ 2 q367 q1596) rfl
                                       have q1599 := @RankCircuits.Cash.L.unpackD ℝ q4 q368 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q1598)
                                       have q1600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999989999⟩) (⟨1, 0, 999989999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q358) rfl
                                       have q1601 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999989999⟩) (⟨0, 1, 999989999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q360) rfl
                                       let q1602 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999989999⟩ q358
                                       have q1603 := @RankCircuits.Cash.Proof.aj ℝ q4 q1602 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999989999⟩ q360)
                                       have q1604 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1600 q1601 q1603
                                       have q1605 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1599 q1581 q1604
                                       have q1606 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1590 q1595) q1605 (@RankCircuits.Cash.Proof.left1 ℝ _ q1593 q1594 _ _ _
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ q1602 _ q1594 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1594 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1602 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1593 _))
                                       have q1607 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q360 (⟨1, 0, 999989999⟩) (⟨0, 1, 999989999⟩) rfl
                                       have q1608 := @RankCircuits.Cash.Proof.right1 ℝ _ q1594 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999989999⟩ q360) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999989999⟩ q360) RankCircuits.Cash.Proof.z q1594 q1607
                                         (@RankCircuits.Cash.Proof.azr ℝ q4 q1594)
                                       let q1609 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999989999⟩ q837
                                       have q1610 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1608 (@RankCircuits.Cash.Proof.aj ℝ q4 q1609 q1594)
                                       let q1611 := RankCircuits.Cash.Proof.node q1609 q1594
                                       have q1612 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1610 (@RankCircuits.Cash.Proof.aj ℝ q4 q1602 q1611)
                                       have q1613 := @RankCircuits.Cash.Proof.aj ℝ q4 q1593 (RankCircuits.Cash.Proof.node q1602 q1611)
                                       have q1614 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1612 q1613
                                       let q1617 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q233 q257) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q656)
                                       have q1618 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q232 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1619 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q232) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q248) q233 q257 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1618 q258 q114
                                       have q1620 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q656)
                                       have q1621 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1619 q1620
                                       have q1622 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q227 q255 q653 q313 (@RankCircuits.Cash.Proof.aj ℝ q4 q233 q257) q1621
                                       have q1623 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q656 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1624 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q232 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1625 := @RankCircuits.Cash.Proof.both ℝ _ q233 q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q232) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q248) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1624 q835 q114
                                       have q1626 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1625 q1623 q114
                                       have q1628 := fun (q1616 : RankCircuits.Cash.L.D q1617 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1622 (RankCircuits.Cash.L.refute _ _ q1448) (RankCircuits.Cash.L.negD _ _ _ q1626 q1616)
                                       have q1629 := @RankCircuits.Cash.L.unpackD ℝ q4 q1617 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1628)
                                       have q1630 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 62499374⟩) (⟨64, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q656) rfl
                                       have q1631 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 62499374⟩) (⟨0, 64, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q232) rfl
                                       have q1632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 62499374⟩) (⟨0, 64, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q248) rfl
                                       let q1633 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 62499374⟩ q232
                                       let q1634 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 62499374⟩ q248
                                       have q1635 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1631 q1632 (@RankCircuits.Cash.Proof.aj ℝ q4 q1633 q1634)
                                       let q1636 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 62499374⟩ q656
                                       have q1637 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1633 q1634) q1636
                                       have q1638 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1635 q1630 q1637
                                       have q1639 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q1359 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1640 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1359 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1641 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q538)
                                       have q1642 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1640 q1641
                                       have q1643 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1355 q535 q306 q1639 q1642
                                       have q1644 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q538 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1645 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1359) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q538) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1359)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q538) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1640 q1644 q114
                                       have q1646 := RankCircuits.Cash.L.negD _ _ 4 q1645 (RankCircuits.Cash.L.packD _ _ q1643)
                                       have q1647 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1359) rfl
                                       have q1648 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q538) rfl
                                       let q1649 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q538
                                       have q1650 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1647 q1648 (@RankCircuits.Cash.Proof.aj ℝ q4 q1360 q1649)
                                       have q1651 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q419 q1650 q1646
                                       have q1652 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q1360 q1649) RankCircuits.Cash.Proof.Kind.eq q1651
                                       have q1653 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 62499374⟩) (⟨0, 1024, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q1359) rfl
                                       have q1654 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 62499374⟩) (⟨512, 0, 62499374⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q538) rfl
                                       let q1655 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 62499374⟩ q1359
                                       let q1656 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 62499374⟩ q538
                                       have q1657 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1653 q1654 (@RankCircuits.Cash.Proof.aj ℝ q4 q1655 q1656)
                                       have q1658 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1629 q1638) (RankCircuits.Cash.Proof.heqMul _ _ _ q1652 q1657)
                                         (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1636 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q1655 q1656 q1636 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1636 q1656) (@RankCircuits.Cash.Proof.aj ℝ _ q1655 _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q1660 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 2048, 62499374⟩) (⟨0, 64, 62499374⟩) (⟨0, 704, 20833124⟩) rfl
                                       let q1661 := RankCircuits.Cash.Proof.leaf ⟨0, 704, 20833124⟩ q248
                                       have q1662 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1660 (@RankCircuits.Cash.Proof.aj ℝ q4 q1593 q1661)
                                       let q1663 := RankCircuits.Cash.Proof.node q1593 q1661
                                       let q1664 := RankCircuits.Cash.Proof.node q1511 q1501
                                       have q1665 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1662 (@RankCircuits.Cash.Proof.aj ℝ q4 q1663 q1664)
                                       let q1666 := RankCircuits.Cash.Proof.node q1633 q1473
                                       let q1667 := RankCircuits.Cash.Proof.node q1663 q1664
                                       have q1668 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1473 q1633) q1665 (@RankCircuits.Cash.Proof.aj ℝ q4 q1666 q1667)
                                       let q1669 := RankCircuits.Cash.Proof.node q1476 q1498
                                       let q1670 := RankCircuits.Cash.Proof.node q1611 (RankCircuits.Cash.Proof.node q1636 q1656)
                                       let q1671 := RankCircuits.Cash.Proof.node q1655 q1602
                                       let q1672 := RankCircuits.Cash.Proof.node q1669 q1670
                                       have q1673 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q1669 q1670) (@RankCircuits.Cash.Proof.aj ℝ q4 q1671 q1672)
                                       have q1674 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1666 q1667) (RankCircuits.Cash.Proof.node q1671 q1672)
                                       have q1675 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1668 q1673 q1674
                                       have q1677 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q248 (⟨1, 0, 9999⟩) (⟨0, 704, 20833124⟩) (⟨22069, 0, 333329999⟩) rfl
                                       let q1678 := RankCircuits.Cash.Proof.leaf ⟨22069, 0, 333329999⟩ q248
                                       have q1679 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1677 (@RankCircuits.Cash.Proof.aj ℝ q4 q1349 q1678)
                                       let q1680 := RankCircuits.Cash.Proof.node q1593 q1401
                                       let q1681 := RankCircuits.Cash.Proof.node q1349 q1678
                                       have q1682 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1401 q1593) q1679 (@RankCircuits.Cash.Proof.aj ℝ q4 q1680 q1681)
                                       let q1683 := RankCircuits.Cash.Proof.node q1680 q1681
                                       have q1684 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1682 (@RankCircuits.Cash.Proof.aj ℝ q4 q1683 q1664)
                                       let q1685 := RankCircuits.Cash.Proof.node q1633 q1386
                                       let q1686 := RankCircuits.Cash.Proof.node q1473 q1282
                                       have q1687 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q1386 q1633) (@RankCircuits.Cash.Proof.ajs ℝ q4 q1282 q1473) (@RankCircuits.Cash.Proof.aj ℝ q4 q1685 q1686)
                                       have q1688 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1685 q1686) (RankCircuits.Cash.Proof.node q1683 q1664)
                                       have q1689 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1687 q1684 q1688
                                       have q1690 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1359 (⟨1024, 0, 62499374⟩) (⟨0, 1024, 62499374⟩) rfl
                                       have q1691 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q358 (⟨0, 1, 999989999⟩) (⟨1, 0, 999989999⟩) rfl
                                       have q1692 := @RankCircuits.Cash.Proof.left1 ℝ _ q1387 q1402 q1602 RankCircuits.Cash.Proof.z q1387 q1691 (@RankCircuits.Cash.Proof.azr ℝ q4 q1387)
                                       have q1693 := @RankCircuits.Cash.Proof.both ℝ _ q1366 q1408 q1655 q1602 RankCircuits.Cash.Proof.z q1387 q1387 q1690 q1692 (@RankCircuits.Cash.Proof.azl ℝ q4 q1387)
                                       have q1694 := @RankCircuits.Cash.Proof.left1 ℝ _ q1410 q1411 q1671 q1387 (RankCircuits.Cash.Proof.node q1410 q1387) q1693 (@RankCircuits.Cash.Proof.aj ℝ q4 q1410 q1387)
                                       have q1695 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1356 (⟨0, 2048, 62499374⟩) (⟨2048, 0, 62499374⟩) rfl
                                       have q1696 := @RankCircuits.Cash.Proof.right0 ℝ _ q1476 q1498 q1367 RankCircuits.Cash.Proof.z q1498 q1695 (@RankCircuits.Cash.Proof.azl ℝ q4 q1498)
                                       have q1697 := @RankCircuits.Cash.Proof.right0 ℝ _ q1669 q1670 q1367 q1498 (RankCircuits.Cash.Proof.node q1498 q1670) q1696 (@RankCircuits.Cash.Proof.aj ℝ q4 q1498 q1670)
                                       have q1698 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q1410 q1387) (RankCircuits.Cash.Proof.node q1498 q1670)
                                       have q1699 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1694 q1697 q1698
                                       have q1700 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1689 q1699 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q1702 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q232 (⟨64, 0, 62499374⟩) (⟨0, 64, 62499374⟩) rfl
                                       have q1703 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q244 (⟨2, 0, 62499374⟩) (⟨0, 2, 62499374⟩) rfl
                                       have q1704 := @RankCircuits.Cash.Proof.both ℝ _ q239 q399 q1633 q1386 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1702 q1703 q114
                                       have q1705 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q409 (⟨2048, 0, 62499374⟩) (⟨0, 2048, 62499374⟩) rfl
                                       have q1706 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q466 (⟨1, 0, 249997499⟩) (⟨0, 1, 249997499⟩) rfl
                                       have q1707 := @RankCircuits.Cash.Proof.both ℝ _ q416 q473 q1473 q1282 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1705 q1706 q114
                                       have q1708 := @RankCircuits.Cash.Proof.both ℝ _ q702 q1212 q1685 q1686 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1704 q1707 q114
                                       have q1709 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q725 (⟨0, 1, 4999⟩) (⟨1, 0, 4999⟩) rfl
                                       have q1710 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q752 (⟨1, 0, 999989999⟩) (⟨0, 1, 999989999⟩) rfl
                                       have q1711 := @RankCircuits.Cash.Proof.both ℝ _ q744 q759 q1593 q1401 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1709 q1710 q114
                                       have q1712 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q810 (⟨0, 2, 624⟩) (⟨2, 0, 624⟩) rfl
                                       have q1713 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q248 (⟨0, 22069, 333329999⟩) (⟨22069, 0, 333329999⟩) rfl
                                       have q1714 := @RankCircuits.Cash.Proof.both ℝ _ q829 q1222 q1349 q1678 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1712 q1713 q114
                                       have q1715 := @RankCircuits.Cash.Proof.both ℝ _ q907 q1225 q1680 q1681 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1711 q1714 q114
                                       have q1716 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1108 (⟨0, 32, 624⟩) (⟨32, 0, 624⟩) rfl
                                       have q1717 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 561, 624⟩) (⟨0, 64, 624⟩) (⟨0, 1, 0⟩) rfl
                                       have q1718 := @RankCircuits.Cash.Proof.both ℝ _ q1123 q1231 q1511 q1501 RankCircuits.Cash.Proof.z q206 q206 q1716 q1717 (@RankCircuits.Cash.Proof.azl ℝ q4 q206)
                                       have q1719 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q907 q1225) q1233 q1683 q1664 RankCircuits.Cash.Proof.z q206 q206 q1715 q1718 (@RankCircuits.Cash.Proof.azl ℝ q4 q206)
                                       have q1720 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q702 q1212) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q907 q1225) q1233)
                                         (RankCircuits.Cash.Proof.node q1685 q1686) (RankCircuits.Cash.Proof.node q1683 q1664) RankCircuits.Cash.Proof.z q206 q206 q1708 q1719 (@RankCircuits.Cash.Proof.azl ℝ q4 q206)
                                       have q1721 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q552 (⟨0, 1, 62499374⟩) (⟨1, 0, 62499374⟩) rfl
                                       have q1722 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q856 (⟨8, 0, 624⟩) (⟨0, 8, 624⟩) rfl
                                       have q1723 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q749 (⟨0, 1, 499994999⟩) (⟨1, 0, 499994999⟩) rfl
                                       have q1724 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q728 (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                                       have q1725 := @RankCircuits.Cash.Proof.both ℝ _ q760 q745 q1283 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 9999⟩ q728) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1723 q1724 q114
                                       have q1726 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1722 q1725 q114
                                       have q1727 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1726 q1721 q114
                                       have q1728 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q1031 (⟨64, 0, 624⟩) (⟨0, 64, 624⟩) rfl
                                       have q1729 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q837 (⟨1, 0, 999989999⟩) (⟨0, 1, 999989999⟩) rfl
                                       have q1730 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q769 (⟨1, 0, 2499⟩) (⟨0, 1, 2499⟩) rfl
                                       have q1731 := @RankCircuits.Cash.Proof.both ℝ _ q900 q785 q1609 q1594 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1729 q1730 q114
                                       have q1732 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q656 (⟨0, 64, 62499374⟩) (⟨64, 0, 62499374⟩) rfl
                                       have q1733 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q538 (⟨0, 512, 62499374⟩) (⟨512, 0, 62499374⟩) rfl
                                       have q1734 := @RankCircuits.Cash.Proof.both ℝ _ q667 q549 q1636 q1656 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1732 q1733 q114
                                       have q1735 := @RankCircuits.Cash.Proof.both ℝ _ q902 q690 q1611 (RankCircuits.Cash.Proof.node q1636 q1656) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1731 q1734 q114
                                       have q1736 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1728 q1735 q114
                                       have q1737 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1727 q1736 q114
                                       have q1738 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1720 q1737 (@RankCircuits.Cash.Proof.azr ℝ q4 q206)
                                       have q1741 := fun (q1 : ¬(Stage.e p).s ≤ q2) => have q1573 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q2 q354 _ _ q345 q1559
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q354 _)) (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q1578 := (fun (q1517 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q846 q366) 5) =>
                                         RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q355 q1574 q1576 q1518 _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q4 q354) q1572 (RankCircuits.Cash.L.packD _ _ q1573)
                                         (RankCircuits.Cash.L.negD _ _ _ q1516 q1517) (@Eq.refl Bool true) :); have q1579 := (RankCircuits.Cash.L.negD _ _ _ q1516 (RankCircuits.Cash.L.refute _ _ q1578) :);
                                         have q1580 := (@RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q839 q361) RankCircuits.Cash.Proof.Kind.gt q1579 :);
                                         have q1585 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1580 q1581 q1584 :);
                                         have q1615 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1585 q1606 q1614 :);
                                         have q1659 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1615 q1658 (@RankCircuits.Cash.Proof.both ℝ _ q1593 _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ q1633 q1634 q1593 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1593 q1634) (@RankCircuits.Cash.Proof.aj ℝ _ q1633 _))
                                         (@RankCircuits.Cash.Proof.both ℝ _ q1602 q1611 q1655 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1602 q1655) (@RankCircuits.Cash.Proof.aj ℝ _ q1611 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q1676 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1515 q1659 q1675 :);
                                         have q1701 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q1423 q1676 q1700 :);
                                         have q1739 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1244 q1701 q1738 :);
                                         have q1740 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q223 q1739 q616 :); (RankCircuits.Cash.Proof.hfalse q1740 :)
                                       exact Classical.byContradiction q1741))
  apply Up.trans_le _ (p.fits.weight_mono p.valid (show {x : Slot p | x.layer.Open} ⊆ P.xs
    from fun x => inc x))
  apply Up.of_linear (p.fits.weight_nonneg p.valid _) (p.fits.weight_nonneg p.valid _)
  have nn := p.fits.weight_nonneg p.valid Set.univ
  rw [full] at nn ⊢
  rw [base,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _
    (nonneg_of_mul_nonneg_right nn (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                        let q4 : ℝ := Nat.cast (Stage.A p)
                                        have q5 := RankCircuits.Cash.Proof.preB q4 _ _ _ 5000 5000 q3
                                        have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
                                        have q8 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2500 2500 q3
                                        have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                        have q11 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1250 1250 q3
                                        have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                        have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 625 625 q3) rfl
                                        have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 624 1 q3) rfl
                                        have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 312 312 q3) rfl
                                        have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 156 156 q3) rfl
                                        have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 78 78 q3) rfl
                                        have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 39 39 q3) rfl
                                        have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 38 1 q3) rfl
                                        have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 19 19 q3) rfl
                                        have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 18 1 q3) rfl
                                        have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 9 9 q3) rfl
                                        have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q3) rfl
                                        have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q3) rfl
                                        have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q3) rfl
                                        have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q3) rfl
                                        let q42 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                        let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                                        let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                        have q45 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                                        have q46 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q43
                                        have q48 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q3
                                        have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                        have q51 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q3
                                        have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                        have q54 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q3
                                        have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                        have q57 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q3
                                        have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                        have q60 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q3
                                        have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                        have q63 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q3
                                        have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                        have q66 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q3
                                        have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                        have q69 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q3
                                        have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                        have q72 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q3
                                        have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                        have q75 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q3
                                        have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                                        have q78 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q3
                                        have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
                                        have q81 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q3
                                        have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
                                        have q84 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q3
                                        have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                        let q87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
                                        have q88 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q87
                                        let q90 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                        let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90
                                        have q92 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q91
                                        have q93 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                        have q94 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                        have q95 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                        have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                        have q97 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                        have q98 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                        have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                        have q100 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                        have q101 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q93 q93 q95 q95 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                          (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q93 q93 q95 q95 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                          (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q98 q98 q99 q100
                                        have q102 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q101 q93 q94 q95 q96 q97
                                        have q103 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                        have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                        have q105 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                        have q106 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q102 q102 q103 q103 q104 q105
                                        have q107 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                        have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                        have q109 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                        have q110 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q106 q106 q107 q107 q108 q109
                                        have q111 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                        have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                        have q113 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                        have q114 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q110 q110 q111 q111 q112 q113
                                        have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                        have q116 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q115 (@RankCircuits.Cash.Proof.azl ℝ q2 q91)
                                        have q117 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                        have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                        have q119 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                        have q120 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q117 q118 (RankCircuits.Cash.L.packD _ _ q119)
                                        have q121 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                        have q122 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                        have q123 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                        have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                        have q125 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q123 q124
                                        have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q125 q99
                                        have q127 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q96
                                        have q128 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q127 q104
                                        have q129 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q128 q108
                                        have q130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q129 q112
                                        have q131 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                        have q132 := @RankCircuits.Cash.Proof.ajs ℝ q2 q91 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                        have q133 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q122 (RankCircuits.Cash.Proof.normNeg _ _ _ q130 q131) q132
                                        have q134 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q133 (Stage.lower p)
                                        have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q136 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                        have q137 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q135 q136
                                        have q138 := RankCircuits.Cash.L.negD _ _ 5 q137 (RankCircuits.Cash.L.packD _ _ q134)
                                        have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                        have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q90) rfl
                                        have q141 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                        have q142 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q121 q141 q138
                                        have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q90 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                        have q145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q143 q144 q136
                                        have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                        have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q90) rfl
                                        have q148 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q91
                                        have q149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q146 q147 q148
                                        have q150 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q117 q149 (RankCircuits.Cash.L.negD _ _ _ q145 q142)
                                        have q151 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨40, 0, 0⟩) rfl
                                        have q152 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q152 rfl
                                        let q154 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q91) 1 RankCircuits.Cash.Proof.eps
                                        have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q154) (@Eq.refl Bool true)
                                        let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q154
                                        have q157 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q156
                                        have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q155 q157
                                        have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q154 (⟨0, 1, 39⟩) (⟨1, 0, 39⟩) rfl
                                        have q161 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q154) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                          (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                          ⟨1, 0, 39⟩ q154) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q159 q160 q136
                                        have q162 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q154))
                                        have q163 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q151 q158 (RankCircuits.Cash.L.negD _ _ _ q161 q162)
                                        have q165 := fun (q89 : RankCircuits.Cash.L.D q91 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q92 q114 q116 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                          (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q89 q120 q150 q163 rfl
                                        have q166 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N p)
                                        have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q168 := @RankCircuits.Cash.Proof.ajs ℝ q2 q91 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
                                        have q169 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q122 (RankCircuits.Cash.Proof.normNeg _ _ _ q166 q167) q168
                                        have q170 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q169 (Stage.cast_N p)
                                        have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q172 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q171 q135 q136
                                        have q173 := RankCircuits.Cash.L.negD _ _ 4 q172 (RankCircuits.Cash.L.packD _ _ q170)
                                        have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q167 q174 q136
                                        have q176 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                          (Stage.N p) 1 RankCircuits.Cash.Proof.eps)) q91 q87 RankCircuits.Cash.Proof.z q91 q171 (@RankCircuits.Cash.Proof.azl ℝ q2 q91)
                                        let q177 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q87) 1 RankCircuits.Cash.Proof.eps
                                        have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q179 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q178 (@RankCircuits.Cash.Proof.azl ℝ q2 q156)
                                        have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q177 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q154 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q182 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q177) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q154) (RankCircuits.Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ q177) q156 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q180 q181 q136
                                        have q183 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q177) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q154))
                                        have q185 := fun (q86 : RankCircuits.Cash.L.D q87 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q92 q88 q176 q179 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q165) q86
                                          (RankCircuits.Cash.L.negD _ _ 4 q175 q173) (RankCircuits.Cash.L.negD _ _ _ q182 q183) (@Eq.refl Bool true)
                                        have q187 := fun (q83 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q85 _ _ _ (RankCircuits.Cash.L.refute _ _ q185) (RankCircuits.Cash.L.refute _ _ q185) q83 rfl
                                        have q189 := fun (q80 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q82 _ _ _ (RankCircuits.Cash.L.refute _ _ q187) (RankCircuits.Cash.L.refute _ _ q185) q80 rfl
                                        have q191 := fun (q77 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q79 _ _ _ (RankCircuits.Cash.L.refute _ _ q189) (RankCircuits.Cash.L.refute _ _ q189) q77 rfl
                                        have q193 := fun (q74 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q76 _ _ _ (RankCircuits.Cash.L.refute _ _ q191) (RankCircuits.Cash.L.refute _ _ q185) q74 rfl
                                        have q195 := fun (q71 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q73 _ _ _ (RankCircuits.Cash.L.refute _ _ q193) (RankCircuits.Cash.L.refute _ _ q193) q71 rfl
                                        have q197 := fun (q68 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q195) (RankCircuits.Cash.L.refute _ _ q185) q68 rfl
                                        have q199 := fun (q65 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q67 _ _ _ (RankCircuits.Cash.L.refute _ _ q197) (RankCircuits.Cash.L.refute _ _ q197) q65 rfl
                                        have q201 := fun (q62 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ _ _ (RankCircuits.Cash.L.refute _ _ q199) (RankCircuits.Cash.L.refute _ _ q185) q62 rfl
                                        have q203 := fun (q59 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ _ _ (RankCircuits.Cash.L.refute _ _ q201) (RankCircuits.Cash.L.refute _ _ q201) q59 rfl
                                        have q205 := fun (q56 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _ (RankCircuits.Cash.L.refute _ _ q203) (RankCircuits.Cash.L.refute _ _ q203) q56 rfl
                                        have q207 := fun (q53 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _ (RankCircuits.Cash.L.refute _ _ q205) (RankCircuits.Cash.L.refute _ _ q185) q53 rfl
                                        have q209 := fun (q50 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ _ _ (RankCircuits.Cash.L.refute _ _ q207) (RankCircuits.Cash.L.refute _ _ q207) q50 rfl
                                        have q211 := fun (q47 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q209) (RankCircuits.Cash.L.refute _ _ q209) q47 rfl
                                        have q212 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q166) q85
                                        have q213 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q212 q166 q82
                                        have q214 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q213 q79
                                        have q215 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q214 q166 q76
                                        have q216 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q215 q73
                                        have q217 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q216 q166 q70
                                        have q218 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q217 q67
                                        have q219 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q218 q166 q64
                                        have q220 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q219 q61
                                        have q221 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q220 q58
                                        have q222 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q221 q166 q55
                                        have q223 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q222 q52
                                        have q224 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q223 q49
                                        have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q226 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q225
                                        have q227 := @RankCircuits.Cash.Proof.aj ℝ q2 q44 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
                                        have q228 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q224 q226 q227
                                        have q229 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q228 (Stage.cast_A p)
                                        have q230 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q231 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q230 (@RankCircuits.Cash.Proof.azr ℝ q2 q44)
                                        let q232 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q43) 1 RankCircuits.Cash.Proof.eps
                                        have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q232 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps)
                                        have q235 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q233 (@RankCircuits.Cash.Proof.azr ℝ q2 q234)
                                        have q236 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q234 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q232))
                                        have q238 := fun (q41 : RankCircuits.Cash.L.D q43 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q45 q46 q231 q235 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q211) q41
                                          (RankCircuits.Cash.L.packD _ _ q229) q236 (@Eq.refl Bool true)
                                        have q240 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ _ _ (RankCircuits.Cash.L.refute _ _ q238) (RankCircuits.Cash.L.refute _ _ q238) q39 rfl
                                        have q242 := fun (q37 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q240) (RankCircuits.Cash.L.refute _ _ q240) q37 rfl
                                        have q244 := fun (q35 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 8 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _ (RankCircuits.Cash.L.refute _ _ q242) (RankCircuits.Cash.L.refute _ _ q242) q35 rfl
                                        have q246 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 9 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q244) (RankCircuits.Cash.L.refute _ _ q238) q33 rfl
                                        have q248 := fun (q31 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 18 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q246) (RankCircuits.Cash.L.refute _ _ q246) q31 rfl
                                        have q250 := fun (q29 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 19 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q248) (RankCircuits.Cash.L.refute _ _ q238) q29 rfl
                                        have q252 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 38 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q250) (RankCircuits.Cash.L.refute _ _ q250) q27 rfl
                                        have q254 := fun (q25 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 39 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q252) (RankCircuits.Cash.L.refute _ _ q238) q25 rfl
                                        have q256 := fun (q23 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 78 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q254) (RankCircuits.Cash.L.refute _ _ q254) q23 rfl
                                        have q258 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 156 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q256) (RankCircuits.Cash.L.refute _ _ q256) q21 rfl
                                        have q260 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 312 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q258) (RankCircuits.Cash.L.refute _ _ q258) q19 rfl
                                        have q262 := fun (q17 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 624 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _ (RankCircuits.Cash.L.refute _ _ q260) (RankCircuits.Cash.L.refute _ _ q260) q17 rfl
                                        have q264 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 625 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _ (RankCircuits.Cash.L.refute _ _ q262) (RankCircuits.Cash.L.refute _ _ q238) q15 rfl
                                        have q266 := fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1250 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q264) (RankCircuits.Cash.L.refute _ _ q264) q13 rfl
                                        have q268 := fun (q10 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2500 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q12 _ _ _ (RankCircuits.Cash.L.refute _ _ q266) (RankCircuits.Cash.L.refute _ _ q266) q10 rfl
                                        have q270 := fun (q7 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 5000 RankCircuits.Cash.Proof.eps)) 6) =>
                                          RankCircuits.Cash.L.Product.conflict _ _ _ q9 _ _ _ (RankCircuits.Cash.L.refute _ _ q268) (RankCircuits.Cash.L.refute _ _ q268) q7 rfl
                                        let q272 := RankCircuits.Cash.Proof.pre q4 10000 RankCircuits.Cash.Proof.eps
                                        let q273 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q272
                                        have q274 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q273
                                        let q275 := RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps
                                        let q276 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q275
                                        have q277 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q276
                                        have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q275 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q279 := @RankCircuits.Cash.Proof.left1 ℝ _ q273 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q275) q276 RankCircuits.Cash.Proof.z q273 q278 (@RankCircuits.Cash.Proof.azr ℝ q2 q273)
                                        let q281 := RankCircuits.Cash.Proof.leaf ⟨17, 0, 0⟩ q275
                                        have q282 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q281
                                        have q283 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨17, 0, 0⟩) rfl
                                        have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17, 0, 0⟩) (⟨17, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q275) rfl
                                        have q286 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.height p)
                                        have q287 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                          (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q136) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q286
                                        let q288 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.height p)) 1 RankCircuits.Cash.Proof.eps
                                        have q289 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q288 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q290 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.height p))
                                        have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q288 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q292 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q288)
                                        have q293 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q290 q291) q292
                                        have q297 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 16⟩) rfl
                                        have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q275) rfl
                                        have q299 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 17) (@RankCircuits.Cash.Proof.normAtom ℝ q2 p.L) q298
                                        have q300 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q299 (RankCircuits.Cash.Proof.normNeg _ _ _ q290 q291) (@RankCircuits.Cash.Proof.aj ℝ _ q281 _)
                                        have q301 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q300 (And.right (Stage.height_rule p))
                                        have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17, 0, 0⟩) (⟨1, 0, 16⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q275) rfl
                                        have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 16⟩) (⟨0, 1, 16⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q288) rfl
                                        have q304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q303 (@RankCircuits.Cash.Proof.aj ℝ _ q276 _)
                                        have q305 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q297 q304 (RankCircuits.Cash.L.packD _ _ q301)
                                        have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 16⟩) (⟨17, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q288) rfl
                                        have q307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q306 (@RankCircuits.Cash.Proof.aj ℝ _ q281 _)
                                        have q308 := RankCircuits.Cash.L.posScaleD _ _ _ _ q283 q307 q305
                                        let q309 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q288
                                        have q310 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q309
                                        have q311 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q289 (@RankCircuits.Cash.Proof.azr ℝ q2 q281)
                                        let q312 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q309) 1 RankCircuits.Cash.Proof.eps
                                        have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q312 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q314 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q281) 1 RankCircuits.Cash.Proof.eps)
                                        have q315 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q313 (@RankCircuits.Cash.Proof.azr ℝ q2 q314)
                                        have q316 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q314 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q312))
                                        have q320 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q275)
                                        have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q275) rfl
                                        have q323 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 15⟩) rfl
                                        have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q275) rfl
                                        have q325 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 16) (@RankCircuits.Cash.Proof.normAtom ℝ q2 p.L) q324
                                        have q326 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q275 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                        have q327 := @RankCircuits.Cash.Proof.ajs ℝ q2 q309 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q275)
                                        have q328 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q290 (RankCircuits.Cash.Proof.normNeg _ _ _ q325 q326) q327
                                        have q329 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q328 (And.left (Stage.height_rule p))
                                        have q330 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q275 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                        have q331 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q330 q291 q136
                                        have q332 := RankCircuits.Cash.L.negD _ _ 5 q331 (RankCircuits.Cash.L.packD _ _ q329)
                                        have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q275) rfl
                                        have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 15⟩) (⟨0, 1, 15⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q288) rfl
                                        have q335 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q333 q334 (@RankCircuits.Cash.Proof.aj ℝ _ q276 _)
                                        have q336 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q323 q335 q332
                                        have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 15⟩) (⟨16, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q288) rfl
                                        have q338 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q321 q337 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                        have q339 := RankCircuits.Cash.L.posScaleD _ _ _ _ q94 q338 q336
                                        have q343 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 2 _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 1 q43 _
                                          (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 q43 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4)) q40) q38) q36
                                        have q344 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q343 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q34
                                        have q345 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q344 q32
                                        have q346 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q345 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q30
                                        have q347 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q346 q28
                                        have q348 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q347 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q26
                                        have q349 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q348 q24
                                        have q350 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q349 q22
                                        have q351 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q350 q20
                                        have q352 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q351 q18
                                        have q353 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q352 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q16
                                        have q354 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q353 q14
                                        have q355 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q354 q12
                                        have q356 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q355 q9
                                        have q357 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q356 q6
                                        have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q272 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q359 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 p.L) (RankCircuits.Cash.Proof.normNeg _ _ _ q357 q358) (@RankCircuits.Cash.Proof.ajs ℝ _ q276 _)
                                        have q360 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q359 (Stage.gap_A p)
                                        have q361 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q272 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q362 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q275 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q361 q362 q136
                                        have q364 := RankCircuits.Cash.L.negD _ _ 5 q363 (RankCircuits.Cash.L.packD _ _ q360)
                                        let q365 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q276) 1 RankCircuits.Cash.Proof.eps
                                        have q366 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q365 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q367 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q273) 1 RankCircuits.Cash.Proof.eps
                                        have q368 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q367)
                                        have q369 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q366 q368
                                        have q370 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q365 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q367 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q372 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q365) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q367) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q365)
                                          (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q367) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q370 q371 q136
                                        have q373 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q365) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q367))
                                        have q376 := RankCircuits.Cash.L.packD _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ _ q273 q6)
                                        have q379 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (Stage.height p)))) => have q294 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q293
                                          (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q295 := (RankCircuits.Cash.L.negD _ _ 5 q289 (RankCircuits.Cash.L.packD _ _ q294) :); have q296 := (RankCircuits.Cash.L.intersect _ 5 6
                                          (RankCircuits.Cash.L.packD _ _ q287) q295 :); have q318 := (fun (q280 : RankCircuits.Cash.L.D q276 2) => have q285 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q283 q284 q280 :);
                                          (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q282 q310 q311 q315 _ _ _ _ q285 q296 q308 q316 (@Eq.refl Bool true) :) :); have q341 := (fun (q319 : RankCircuits.Cash.L.D q276 1) =>
                                          have q322 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q94 q321 q319 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q320 q310 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q309 _ _ q289
                                          (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q313 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ _ q322 q296 q339 (@RankCircuits.Cash.L.topD ℝ _ _) rfl :) :);
                                          have q342 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q318) (RankCircuits.Cash.L.refute _ _ q341) :); have q375 := (fun (q271 : RankCircuits.Cash.L.D q273 1) =>
                                          RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q274 q277 q279 q369 _ _ 6 7 q271 q342 q364 (RankCircuits.Cash.L.negD _ _ _ q372 q373) (@Eq.refl Bool true) :);
                                          have q377 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q375) q376 :);
                                          (RankCircuits.Cash.L.Product.conflict _ _ _ q6 _ _ _ (RankCircuits.Cash.L.refute _ _ q270) (RankCircuits.Cash.L.refute _ _ q270) q377 rfl :)
                                        exact Classical.byContradiction q379)))
  have a : 1 ≤ p.L := by (set_option backward.isDefEq.respectTransparency false in
                          let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          let q4 : ℝ := Nat.cast (Stage.A p)
                          let q5 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                          let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                          let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                          let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                          have q9 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q6
                          have q10 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                          have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q12 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.azl ℝ q3 q6)
                          have q13 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                          have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q16
                          have q18 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                          have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q17 q18
                          let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                          have q23 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q22
                          have q25 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                          have q26 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q25
                          have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                          have q29 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q25
                          have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                          have q32 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q25
                          have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                          have q35 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q25
                          have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                          have q38 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q25
                          have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                          have q41 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q25
                          have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                          have q44 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q25
                          have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                          have q47 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q25
                          have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                          have q50 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q25
                          have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
                          have q53 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q25
                          have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                          have q56 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q25
                          have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                          have q59 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q25
                          have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                          have q62 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q25
                          have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
                          let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
                          have q66 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q65
                          let q68 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                          let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                          have q70 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q69
                          have q71 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q72 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl
                          have q73 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                          have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q25 rfl
                          have q75 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩)
                            (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                          have q76 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                          have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q25 rfl
                          have q78 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                            (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                          have q79 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q71 q71 q73 q73 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q25 rfl)
                            (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q71 q71 q73 q73 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q25 rfl)
                            (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q76 q76 q77 q78
                          have q80 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q79 q71 q72 q73 q74 q75
                          have q81 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl
                          have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q25 rfl
                          have q83 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩)
                            (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                          have q84 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q80 q80 q81 q81 q82 q83
                          have q85 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1024, 0, 0⟩) rfl
                          have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q25 rfl
                          have q87 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩)
                            (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                          have q88 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q84 q84 q85 q85 q86 q87
                          have q89 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1048576, 0, 0⟩) rfl
                          have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q25 rfl
                          have q91 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩)
                            (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                          have q92 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q88 q88 q89 q89 q90 q91
                          have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                          have q94 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q69 (RankCircuits.Cash.Proof.leaf
                            ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q69 q93 (@RankCircuits.Cash.Proof.azl ℝ q3 q69)
                          have q95 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1099511627776, 0, 0⟩) rfl
                          have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q25 rfl
                          have q97 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q95 q96 (RankCircuits.Cash.L.packD _ _ q13)
                          have q98 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1099511627775⟩) rfl
                          have q99 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast p.n)
                          have q100 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2)
                          have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q25 rfl
                          have q102 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q100 q101
                          have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q102 q77
                          have q104 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q103 (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q74
                          have q105 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q104 q82
                          have q106 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q105 q86
                          have q107 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q106 q90
                          have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                          have q109 := @RankCircuits.Cash.Proof.ajs ℝ q3 q69 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q110 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q99 (RankCircuits.Cash.Proof.normNeg _ _ _ q107 q108) q109
                          have q111 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q110 (Stage.lower p)
                          have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q113 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                          have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q93 q112 q113
                          have q115 := RankCircuits.Cash.L.negD _ _ 5 q114 (RankCircuits.Cash.L.packD _ _ q111)
                          have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q25 rfl
                          have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q68) rfl
                          have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q116 q117 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q119 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q98 q118 q115
                          have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q68 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                          have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q120 q121 q113
                          have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q25 rfl
                          have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q68) rfl
                          have q125 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q69
                          have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q123 q124 q125
                          have q127 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q95 q126 (RankCircuits.Cash.L.negD _ _ _ q122 q119)
                          have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                          let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q69) 1 RankCircuits.Cash.Proof.eps)
                          have q130 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q128 (@RankCircuits.Cash.Proof.azr ℝ q3 q129)
                          have q131 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q129 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                          have q133 := fun (q67 : RankCircuits.Cash.L.D q69 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q70 q92 q94 q130 _ _ _ _ q67 q97 q127 q131 (@Eq.refl Bool true)
                          have q134 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Stage.N p)
                          have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q136 := @RankCircuits.Cash.Proof.ajs ℝ q3 q69 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
                          have q137 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q99 (RankCircuits.Cash.Proof.normNeg _ _ _ q134 q135) q136
                          have q138 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q137 (Stage.cast_N p)
                          have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q112 q113
                          have q141 := RankCircuits.Cash.L.negD _ _ 4 q140 (RankCircuits.Cash.L.packD _ _ q138)
                          have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q142 q113
                          have q144 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.azl ℝ q3 q69)
                          let q145 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q65) 1 RankCircuits.Cash.Proof.eps
                          have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q147 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.azr ℝ q3 q129)
                          have q148 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q129 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145))
                          have q150 := fun (q64 : RankCircuits.Cash.L.D q65 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q70 q66 q144 q147 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q133) q64
                            (RankCircuits.Cash.L.negD _ _ 4 q143 q141) q148 (@Eq.refl Bool true)
                          have q152 := fun (q61 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q63 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q150) q61 rfl
                          have q154 := fun (q58 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q60 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q150) q58 rfl
                          have q156 := fun (q55 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q57 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154) q55 rfl
                          have q158 := fun (q52 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q54 _ _ _ (RankCircuits.Cash.L.refute _ _ q156) (RankCircuits.Cash.L.refute _ _ q150) q52 rfl
                          have q160 := fun (q49 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ _ _ (RankCircuits.Cash.L.refute _ _ q158) (RankCircuits.Cash.L.refute _ _ q158) q49 rfl
                          have q162 := fun (q46 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q48 _ _ _ (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.refute _ _ q150) q46 rfl
                          have q164 := fun (q43 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q45 _ _ _ (RankCircuits.Cash.L.refute _ _ q162) (RankCircuits.Cash.L.refute _ _ q162) q43 rfl
                          have q166 := fun (q40 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _ (RankCircuits.Cash.L.refute _ _ q164) (RankCircuits.Cash.L.refute _ _ q150) q40 rfl
                          have q168 := fun (q37 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ _ _ (RankCircuits.Cash.L.refute _ _ q166) (RankCircuits.Cash.L.refute _ _ q166) q37 rfl
                          have q170 := fun (q34 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _ (RankCircuits.Cash.L.refute _ _ q168) (RankCircuits.Cash.L.refute _ _ q168) q34 rfl
                          have q172 := fun (q31 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _ (RankCircuits.Cash.L.refute _ _ q170) (RankCircuits.Cash.L.refute _ _ q150) q31 rfl
                          have q174 := fun (q28 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                            RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q172) (RankCircuits.Cash.L.refute _ _ q172) q28 rfl
                          have q176 := fun (q24 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _ (RankCircuits.Cash.L.refute _ _ q174) (RankCircuits.Cash.L.refute _ _ q174) q24 rfl
                          have q177 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q134) q63
                          have q178 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q177 q134 q60
                          have q179 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q178 q57
                          have q180 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q179 q134 q54
                          have q181 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q180 q51
                          have q182 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q181 q134 q48
                          have q183 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q182 q45
                          have q184 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q183 q134 q42
                          have q185 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q184 q39
                          have q186 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q185 q36
                          have q187 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q186 q134 q33
                          have q188 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q187 q30
                          have q189 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q188 q27
                          have q190 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q189 q17 (@RankCircuits.Cash.Proof.aj ℝ _ q22 _)
                          have q191 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q190 (Stage.cast_A p)
                          have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q193 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q192 (@RankCircuits.Cash.Proof.azr ℝ q3 q22)
                          have q194 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q195 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
                          have q196 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q195)
                          have q197 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q194 q196
                          have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q200 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                          have q201 := @RankCircuits.Cash.Proof.both ℝ _ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q195) q200 (RankCircuits.Cash.Proof.leaf
                            ⟨1, 0, 0⟩ q195) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q198 q199 q113
                          have q202 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q195))
                          have q204 := fun (q21 : RankCircuits.Cash.L.D q6 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q23 q9 q193 q197 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q176) q21 (RankCircuits.Cash.L.packD _ _ q191)
                            (RankCircuits.Cash.L.negD _ _ _ q201 q202) (@Eq.refl Bool true)
                          have q205 := @RankCircuits.Cash.L.weaken ℝ _ q6 1 3 rfl (RankCircuits.Cash.L.refute _ _ q204)
                          have q207 := fun (q15 : q4 = 0) => have q20 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q19 q15 :); have q206 := (RankCircuits.Cash.L.intersect _ 4 3
                            (RankCircuits.Cash.L.packD _ _ q20) (RankCircuits.Cash.L.negD _ _ _ q16 q205) :); (RankCircuits.Cash.L.botD _ q206 :)
                          have q213 := fun (q14 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) 1) => have q211 := (fun
                            (q208 : 1 ≤ q4) => have q209 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ q6 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4)
                            (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) q120) (@RankCircuits.Cash.Proof.ajs ℝ _ q6 _)) q208 :); have q210 := (RankCircuits.Cash.L.intersect _ 5 2
                            (RankCircuits.Cash.L.packD _ _ q209) (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q6 _ _ _ q120 q192 q113) q14) :); (RankCircuits.Cash.L.botD _ q210 :) :);
                            (Or.elim (RankCircuits.Cash.L.Rules.natGap (Stage.A p)) q207 q211 :)
                          have q214 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q120 q192 q113
                          have q215 := RankCircuits.Cash.L.negD _ _ _ q214 (RankCircuits.Cash.L.refute _ _ q213)
                          have q217 := fun (q2 : RankCircuits.Cash.L.D q8 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 q10 q12 (@RankCircuits.Cash.Proof.azr ℝ q3 q8) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ q3 q6)
                            (RankCircuits.Cash.L.packD _ _ q13) q215 q2 rfl
                          have q218 := @RankCircuits.Cash.L.unpackD ℝ q3 q8 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q217)
                          have q219 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                          have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 39 39 q25) rfl
                          let q221 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 39 RankCircuits.Cash.Proof.eps)
                          have q222 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q221
                          let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 78 RankCircuits.Cash.Proof.eps)
                          have q224 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q223
                          let q225 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q221) 1 RankCircuits.Cash.Proof.eps
                          have q226 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q225 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q227 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q225 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q228 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q223) 1 RankCircuits.Cash.Proof.eps
                          let q229 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q228
                          have q230 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q227 (@RankCircuits.Cash.Proof.azl ℝ q3 q229)
                          have q231 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q222 q224 q220 q226 q230
                          have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q228 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q233 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q227 q232 q113
                          have q234 := RankCircuits.Cash.L.negD _ _ 4 q233 (RankCircuits.Cash.L.packD _ _ q231)
                          have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q225) (@Eq.refl Bool true)
                          have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q228) rfl
                          let q237 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225
                          let q238 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q228
                          have q239 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q235 q236 (@RankCircuits.Cash.Proof.aj ℝ q3 q237 q238)
                          have q240 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q219 q239 q234
                          have q241 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q237 q238) RankCircuits.Cash.Proof.Kind.eq q240
                          have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q225) rfl
                          have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 624⟩) (⟨8, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q228) rfl
                          have q244 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q225) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 624⟩ q228)
                          have q245 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q242 q243 q244
                          have q246 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1250 1250 q25
                          have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q246 rfl
                          let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1250 RankCircuits.Cash.Proof.eps)
                          have q249 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q248
                          let q250 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2500 RankCircuits.Cash.Proof.eps)
                          have q251 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q250
                          let q252 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q248) 1 RankCircuits.Cash.Proof.eps
                          have q253 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q252 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q252 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q255 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q250) 1 RankCircuits.Cash.Proof.eps
                          let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255
                          have q257 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q254 (@RankCircuits.Cash.Proof.azl ℝ q3 q256)
                          have q258 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q249 q251 q247 q253 q257
                          have q259 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q255 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q260 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q254 q259 q113
                          have q261 := RankCircuits.Cash.L.negD _ _ 4 q260 (RankCircuits.Cash.L.packD _ _ q258)
                          have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q252) (@Eq.refl Bool true)
                          have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q255) rfl
                          let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q252
                          let q265 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q255
                          have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q262 q263 (@RankCircuits.Cash.Proof.aj ℝ q3 q264 q265)
                          have q267 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q219 q266 q261
                          have q268 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q264 q265) RankCircuits.Cash.Proof.Kind.eq q267
                          have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1249⟩) (⟨0, 1, 1249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q252) rfl
                          have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1249⟩) (⟨1, 0, 2499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q255) rfl
                          have q271 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1249⟩ q252) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2499⟩ q255)
                          have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q270 q271
                          have q273 := RankCircuits.Cash.Proof.preB q4 _ _ _ 625 625 q25
                          have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q273 rfl
                          let q275 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 625 RankCircuits.Cash.Proof.eps)
                          have q276 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q275
                          let q277 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q275) 1 RankCircuits.Cash.Proof.eps
                          have q278 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q277 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q277 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q280 := @RankCircuits.Cash.Proof.left1 ℝ _ q264 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q277) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q277) RankCircuits.Cash.Proof.z q264 q279
                            (@RankCircuits.Cash.Proof.azr ℝ q3 q264)
                          have q281 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q276 q249 q274 q278 q280
                          have q282 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q281)
                          have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1249⟩) (⟨1, 0, 1249⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q252) rfl
                          have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1249⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q277) (@Eq.refl Bool true)
                          have q285 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1249⟩ q252) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q277)
                          have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q283 q284 q285
                          have q287 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q268 q272) (RankCircuits.Cash.Proof.heqMul _ _ _ q282 q286) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                            (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q252 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q288 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q241 q245) q287 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          let q290 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 8 RankCircuits.Cash.Proof.eps)
                          let q291 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q290) 1 RankCircuits.Cash.Proof.eps
                          let q292 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q291
                          let q293 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 9 RankCircuits.Cash.Proof.eps)
                          let q294 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q293) 1 RankCircuits.Cash.Proof.eps
                          let q295 := RankCircuits.Cash.Proof.node q292 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q294) q8)
                          have q296 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q290
                          have q297 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q293
                          have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q25) rfl
                          have q299 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q291 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q300 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q294
                          have q301 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q194 (@RankCircuits.Cash.Proof.azr ℝ q3 q300)
                          have q302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q299 q301 (@RankCircuits.Cash.Proof.azl ℝ q3 q300)
                          have q303 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q296 q9 q297 q298 (@RankCircuits.Cash.Proof.aj ℝ q3 q292 q8) q302
                          have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q25) rfl
                          let q308 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 RankCircuits.Cash.Proof.eps)
                          have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q25) rfl
                          let q311 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)
                          have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q25) rfl
                          have q314 := fun (q310 : RankCircuits.Cash.L.D q311 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q312 _ _ _ (RankCircuits.Cash.L.refute _ _ q204) (RankCircuits.Cash.L.refute _ _ q204) q310 rfl
                          have q316 := fun (q307 : RankCircuits.Cash.L.D q308 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q309 _ _ _ (RankCircuits.Cash.L.refute _ _ q314) (RankCircuits.Cash.L.refute _ _ q314) q307 rfl
                          have q318 := fun (q305 : RankCircuits.Cash.L.D q290 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q306 _ _ _ (RankCircuits.Cash.L.refute _ _ q316) (RankCircuits.Cash.L.refute _ _ q316) q305 rfl
                          have q320 := fun (q304 : RankCircuits.Cash.L.D q293 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q298 _ _ _ (RankCircuits.Cash.L.refute _ _ q318) (RankCircuits.Cash.L.refute _ _ q204) q304 rfl
                          have q321 := @RankCircuits.Cash.L.weaken ℝ _ q293 1 3 rfl (RankCircuits.Cash.L.refute _ _ q320)
                          have q322 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q291 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q323 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q294 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q324 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q294) q8 q300 q200 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q323 q198 q113
                          have q325 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q322 q324 q113
                          have q327 := fun (q289 : RankCircuits.Cash.L.D q295 3) => RankCircuits.Cash.L.orClash _ _ _ _ q303 q321 (RankCircuits.Cash.L.negD _ _ _ q325 q289)
                          have q328 := @RankCircuits.Cash.L.unpackD ℝ q3 q295 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q327)
                          have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q291) (@Eq.refl Bool true)
                          have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 624⟩) (⟨64, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q294) (@Eq.refl Bool true)
                          have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                          let q332 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 624⟩ q294
                          let q333 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q7
                          have q334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q330 q331 (@RankCircuits.Cash.Proof.aj ℝ q3 q332 q333)
                          let q335 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q291
                          have q336 := @RankCircuits.Cash.Proof.aj ℝ q3 q335 (RankCircuits.Cash.Proof.node q332 q333)
                          have q337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q329 q334 q336
                          let q339 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps)
                          let q340 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q339) 1 RankCircuits.Cash.Proof.eps
                          let q341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q340
                          have q342 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q339
                          have q343 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.azl ℝ q3 q339)
                          let q346 := RankCircuits.Cash.Proof.pre q4 10000 RankCircuits.Cash.Proof.eps
                          let q347 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q346
                          have q348 := RankCircuits.Cash.Proof.preB q4 _ _ _ 5000 5000 q25
                          have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q348 rfl
                          let q351 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 5000 RankCircuits.Cash.Proof.eps)
                          have q352 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2500 2500 q25
                          have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q352 rfl
                          have q357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 624 1 q25) rfl
                          let q359 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 624 RankCircuits.Cash.Proof.eps)
                          have q360 := RankCircuits.Cash.Proof.preB q4 _ _ _ 312 312 q25
                          have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q360 rfl
                          let q363 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 312 RankCircuits.Cash.Proof.eps)
                          have q364 := RankCircuits.Cash.Proof.preB q4 _ _ _ 156 156 q25
                          have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q364 rfl
                          let q367 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 156 RankCircuits.Cash.Proof.eps)
                          have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 78 78 q25) rfl
                          have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 38 1 q25) rfl
                          let q373 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 38 RankCircuits.Cash.Proof.eps)
                          have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 19 19 q25) rfl
                          let q376 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 19 RankCircuits.Cash.Proof.eps)
                          have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 18 1 q25) rfl
                          let q379 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 18 RankCircuits.Cash.Proof.eps)
                          have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 9 9 q25) rfl
                          have q382 := fun (q378 : RankCircuits.Cash.L.D q379 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q380 _ _ _ (RankCircuits.Cash.L.refute _ _ q320) (RankCircuits.Cash.L.refute _ _ q320) q378 rfl
                          have q384 := fun (q375 : RankCircuits.Cash.L.D q376 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q377 _ _ _ (RankCircuits.Cash.L.refute _ _ q382) (RankCircuits.Cash.L.refute _ _ q204) q375 rfl
                          have q386 := fun (q372 : RankCircuits.Cash.L.D q373 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q374 _ _ _ (RankCircuits.Cash.L.refute _ _ q384) (RankCircuits.Cash.L.refute _ _ q384) q372 rfl
                          have q388 := fun (q370 : RankCircuits.Cash.L.D q221 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q371 _ _ _ (RankCircuits.Cash.L.refute _ _ q386) (RankCircuits.Cash.L.refute _ _ q204) q370 rfl
                          have q390 := fun (q369 : RankCircuits.Cash.L.D q223 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q220 _ _ _ (RankCircuits.Cash.L.refute _ _ q388) (RankCircuits.Cash.L.refute _ _ q388) q369 rfl
                          have q392 := fun (q366 : RankCircuits.Cash.L.D q367 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q368 _ _ _ (RankCircuits.Cash.L.refute _ _ q390) (RankCircuits.Cash.L.refute _ _ q390) q366 rfl
                          have q394 := fun (q362 : RankCircuits.Cash.L.D q363 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q365 _ _ _ (RankCircuits.Cash.L.refute _ _ q392) (RankCircuits.Cash.L.refute _ _ q392) q362 rfl
                          have q396 := fun (q358 : RankCircuits.Cash.L.D q359 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q361 _ _ _ (RankCircuits.Cash.L.refute _ _ q394) (RankCircuits.Cash.L.refute _ _ q394) q358 rfl
                          have q398 := fun (q356 : RankCircuits.Cash.L.D q275 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q357 _ _ _ (RankCircuits.Cash.L.refute _ _ q396) (RankCircuits.Cash.L.refute _ _ q204) q356 rfl
                          have q400 := fun (q355 : RankCircuits.Cash.L.D q248 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q274 _ _ _ (RankCircuits.Cash.L.refute _ _ q398) (RankCircuits.Cash.L.refute _ _ q398) q355 rfl
                          have q402 := fun (q354 : RankCircuits.Cash.L.D q250 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q247 _ _ _ (RankCircuits.Cash.L.refute _ _ q400) (RankCircuits.Cash.L.refute _ _ q400) q354 rfl
                          have q404 := fun (q350 : RankCircuits.Cash.L.D q351 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q353 _ _ _ (RankCircuits.Cash.L.refute _ _ q402) (RankCircuits.Cash.L.refute _ _ q402) q350 rfl
                          have q406 := fun (q345 : RankCircuits.Cash.L.D q347 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q349 _ _ _ (RankCircuits.Cash.L.refute _ _ q404) (RankCircuits.Cash.L.refute _ _ q404) q345 rfl
                          have q407 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4)
                          have q408 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q407 q312
                          have q409 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q408 q309
                          have q410 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q409 q306
                          have q411 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q410 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q298
                          have q412 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q411 q380
                          have q413 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q412 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q377
                          have q414 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q413 q374
                          have q415 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q414 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q371
                          have q416 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q415 q220
                          have q417 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q416 q368
                          have q418 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q417 q365
                          have q419 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q418 q361
                          have q420 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q419 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q357
                          have q421 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q420 q274
                          have q422 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q421 q247
                          have q423 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q422 q353
                          have q424 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q423 q349
                          have q425 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q346 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q426 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 p.L) (RankCircuits.Cash.Proof.normNeg _ _ _ q424 q425) (@RankCircuits.Cash.Proof.ajs ℝ _ q339 _)
                          have q427 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q426 (Stage.gap_A p)
                          have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q346 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q430 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q428 q429 q113
                          have q431 := RankCircuits.Cash.L.negD _ _ 5 q430 (RankCircuits.Cash.L.packD _ _ q427)
                          have q432 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q347
                          have q433 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q434 := @RankCircuits.Cash.Proof.left1 ℝ _ q347 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps)) q339 RankCircuits.Cash.Proof.z q347 q433
                            (@RankCircuits.Cash.Proof.azr ℝ q3 q347)
                          have q435 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q340 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q436 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q347) 1 RankCircuits.Cash.Proof.eps
                          have q437 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q436)
                          have q438 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q435 q437
                          have q439 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q340 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q440 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q436 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q441 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q439 q440 q113
                          let q442 := RankCircuits.Cash.Proof.node q341 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q436)
                          have q443 := RankCircuits.Cash.L.negD _ _ _ q441 (@RankCircuits.Cash.L.topD ℝ q3 q442)
                          have q445 := fun (q344 : RankCircuits.Cash.L.D q339 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q432 q342 q434 q438 _ _ 6 7 (RankCircuits.Cash.L.refute _ _ q406) q344 q431 q443 (@Eq.refl Bool true)
                          have q446 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q447 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q120 q433 q113
                          have q454 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 9999⟩) rfl
                          have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q340) rfl
                          have q457 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q351
                          have q458 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q255 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q459 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q255 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q460 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q351) 1 RankCircuits.Cash.Proof.eps
                          let q461 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q460
                          have q462 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q459 (@RankCircuits.Cash.Proof.azl ℝ q3 q461)
                          have q463 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q251 q457 q353 q458 q462
                          have q464 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q460 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q465 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q459 q464 q113
                          have q466 := RankCircuits.Cash.L.negD _ _ 4 q465 (RankCircuits.Cash.L.packD _ _ q463)
                          have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q255) rfl
                          have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q460) rfl
                          have q469 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q467 q468 (@RankCircuits.Cash.Proof.aj ℝ _ q256 _)
                          have q470 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q219 q469 q466
                          have q471 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q256 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q460)) RankCircuits.Cash.Proof.Kind.eq q470
                          have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 2499⟩) (⟨0, 1, 2499⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q255) rfl
                          have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 2499⟩) (⟨1, 0, 4999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q460) rfl
                          have q474 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q472 q473 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q477 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q367
                          have q478 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q228 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q479 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q228 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q480 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q367) 1 RankCircuits.Cash.Proof.eps
                          let q481 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q480
                          have q482 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q479 (@RankCircuits.Cash.Proof.azl ℝ q3 q481)
                          have q483 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q224 q477 q368 q478 q482
                          have q484 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q480 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q485 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q479 q484 q113
                          have q486 := RankCircuits.Cash.L.negD _ _ 4 q485 (RankCircuits.Cash.L.packD _ _ q483)
                          have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q228) rfl
                          have q488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q480) rfl
                          have q489 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q487 q488 (@RankCircuits.Cash.Proof.aj ℝ _ q229 _)
                          have q490 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q219 q489 q486
                          have q491 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q229 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q480)) RankCircuits.Cash.Proof.Kind.eq q490
                          have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 624⟩) (⟨0, 8, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q228) rfl
                          have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 624⟩) (⟨4, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q480) rfl
                          have q494 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q492 q493 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          let q496 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q277
                          let q497 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q359) 1 RankCircuits.Cash.Proof.eps
                          let q498 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q496 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q497)) q200
                          have q499 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q359
                          let q500 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q497
                          have q501 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q497 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q502 := @RankCircuits.Cash.Proof.left1 ℝ _ q496 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q497) q500 RankCircuits.Cash.Proof.z q496 q501 (@RankCircuits.Cash.Proof.azr ℝ q3 q496)
                          have q503 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q502 q194 (@RankCircuits.Cash.Proof.azr ℝ q3 q496)
                          have q504 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q499 q9 q276 q357 (@RankCircuits.Cash.Proof.aj ℝ q3 q500 q8) q503
                          have q505 := @RankCircuits.Cash.L.weaken ℝ _ q275 1 3 rfl (RankCircuits.Cash.L.refute _ _ q398)
                          have q507 := fun (q495 : RankCircuits.Cash.L.D q498 3) => RankCircuits.Cash.L.orClash _ _ _ _ q504 q505 q495
                          have q508 := @RankCircuits.Cash.L.unpackD ℝ q3 q498 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q507)
                          have q509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 624⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                          have q510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 624⟩) (⟨1, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q277) rfl
                          have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 624⟩) (⟨0, 1, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q497) (@Eq.refl Bool true)
                          let q512 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 624⟩ q277
                          let q513 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q497
                          have q514 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q510 q511 (@RankCircuits.Cash.Proof.aj ℝ q3 q512 q513)
                          have q515 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q512 q513) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q7)
                          have q516 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q514 q509 q515
                          let q518 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q373) 1 RankCircuits.Cash.Proof.eps
                          let q519 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q237 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q518)) q200
                          have q520 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q373
                          let q521 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q518
                          have q522 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q518 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q523 := @RankCircuits.Cash.Proof.left1 ℝ _ q237 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q518) q521 RankCircuits.Cash.Proof.z q237 q522 (@RankCircuits.Cash.Proof.azr ℝ q3 q237)
                          have q524 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q523 q194 (@RankCircuits.Cash.Proof.azr ℝ q3 q237)
                          have q525 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q520 q9 q222 q371 (@RankCircuits.Cash.Proof.aj ℝ q3 q521 q8) q524
                          have q526 := @RankCircuits.Cash.L.weaken ℝ _ q221 1 3 rfl (RankCircuits.Cash.L.refute _ _ q388)
                          have q528 := fun (q517 : RankCircuits.Cash.L.D q519 3) => RankCircuits.Cash.L.orClash _ _ _ _ q525 q526 q517
                          have q529 := @RankCircuits.Cash.L.unpackD ℝ q3 q519 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q528)
                          have q530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                          have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 624⟩) (⟨16, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q225) rfl
                          have q532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 624⟩) (⟨0, 16, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q518) (@Eq.refl Bool true)
                          let q533 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 624⟩ q225
                          let q534 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q518
                          have q535 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q531 q532 (@RankCircuits.Cash.Proof.aj ℝ q3 q533 q534)
                          have q536 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q533 q534) (RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q7)
                          have q537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q535 q530 q536
                          have q538 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 1, 624⟩) (⟨0, 16, 624⟩) (⟨0, 17, 624⟩) rfl
                          let q539 := RankCircuits.Cash.Proof.node q533 q512
                          let q540 := RankCircuits.Cash.Proof.node q513 q534
                          have q541 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q512 q533) (@RankCircuits.Cash.Proof.aj ℝ q3 q513 q534) (@RankCircuits.Cash.Proof.aj ℝ q3 q539 q540)
                          have q542 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q539 q540) (RankCircuits.Cash.Proof.leaf ⟨0, 17, 624⟩ q7)
                          have q543 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q541 q538 q542
                          have q544 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q508 q516) (RankCircuits.Cash.Proof.heqMul _ _ _ q529 q537) q543
                          let q546 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q379) 1 RankCircuits.Cash.Proof.eps
                          let q547 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q546
                          let q548 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q376) 1 RankCircuits.Cash.Proof.eps
                          let q549 := RankCircuits.Cash.Proof.node q547 (RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q548))
                          have q550 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q379
                          have q551 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q376
                          have q552 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q546 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q553 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q548)
                          have q554 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q194 q553
                          have q555 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q552 q554 q553
                          have q556 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q550 q9 q551 q377 (@RankCircuits.Cash.Proof.aj ℝ q3 q547 q8) q555
                          have q557 := @RankCircuits.Cash.L.weaken ℝ _ q376 1 3 rfl (RankCircuits.Cash.L.refute _ _ q384)
                          have q558 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q546 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q559 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q548 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q560 := @RankCircuits.Cash.Proof.both ℝ _ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q548) q200 (RankCircuits.Cash.Proof.leaf
                            ⟨1, 0, 0⟩ q548) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q198 q559 q113
                          have q561 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q558 q560 q113
                          have q563 := fun (q545 : RankCircuits.Cash.L.D q549 3) => RankCircuits.Cash.L.orClash _ _ _ _ q556 q557 (RankCircuits.Cash.L.negD _ _ _ q561 q545)
                          have q564 := @RankCircuits.Cash.L.unpackD ℝ q3 q549 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q563)
                          have q565 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q546) (@Eq.refl Bool true)
                          have q566 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                          have q567 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 624⟩) (⟨32, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q548) (@Eq.refl Bool true)
                          let q568 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q7
                          let q569 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 624⟩ q548
                          have q570 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q566 q567 (@RankCircuits.Cash.Proof.aj ℝ q3 q568 q569)
                          let q571 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q546
                          have q572 := @RankCircuits.Cash.Proof.aj ℝ q3 q571 (RankCircuits.Cash.Proof.node q568 q569)
                          have q573 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q565 q570 q572
                          let q574 := RankCircuits.Cash.Proof.node q540 q571
                          have q575 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q540 q571) (@RankCircuits.Cash.Proof.aj ℝ q3 q539 q574)
                          have q576 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 17, 624⟩) (⟨0, 32, 624⟩) (⟨0, 49, 624⟩) rfl
                          let q577 := RankCircuits.Cash.Proof.leaf ⟨0, 49, 624⟩ q7
                          have q578 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q576 (@RankCircuits.Cash.Proof.aj ℝ q3 q577 q569)
                          have q579 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q539 q574) (RankCircuits.Cash.Proof.node q577 q569)
                          have q580 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q575 q578 q579
                          have q581 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q544 (RankCircuits.Cash.Proof.heqMul _ _ _ q564 q573) q580
                          have q582 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q491 q494) q581 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                            (@RankCircuits.Cash.Proof.right1 ℝ _ q539 q574 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q574) (@RankCircuits.Cash.Proof.aj ℝ _ q539 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q577 q569 _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ q577) (@RankCircuits.Cash.Proof.aj ℝ _ _ q569)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q583 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 64, 624⟩) (⟨0, 49, 624⟩) (⟨0, 113, 624⟩) rfl
                          let q584 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 624⟩ q480
                          let q585 := RankCircuits.Cash.Proof.leaf ⟨0, 113, 624⟩ q7
                          have q586 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q583 (@RankCircuits.Cash.Proof.aj ℝ q3 q584 q585)
                          let q587 := RankCircuits.Cash.Proof.node q584 q585
                          have q588 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q586 (@RankCircuits.Cash.Proof.aj ℝ q3 q587 q569)
                          let q589 := RankCircuits.Cash.Proof.node q332 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 4999⟩ q460)
                          let q590 := RankCircuits.Cash.Proof.node q587 q569
                          have q591 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q588 (@RankCircuits.Cash.Proof.aj ℝ q3 q589 q590)
                          let q592 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 9999⟩ q340
                          let q593 := RankCircuits.Cash.Proof.node q335 (RankCircuits.Cash.Proof.node q592 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2499⟩ q255))
                          let q594 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 8, 624⟩ q228) q574
                          let q595 := RankCircuits.Cash.Proof.node q593 q594
                          have q596 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q593 q594) (@RankCircuits.Cash.Proof.aj ℝ q3 q539 q595)
                          let q597 := RankCircuits.Cash.Proof.node q589 q590
                          have q598 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q539 q595) q597
                          have q599 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q596 q591 q598
                          have q601 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q255 (⟨1, 0, 2499⟩) (⟨0, 1, 2499⟩) rfl
                          have q602 := @RankCircuits.Cash.Proof.right1 ℝ _ q592 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2499⟩ q255) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2499⟩ q255) RankCircuits.Cash.Proof.z q592 q601
                            (@RankCircuits.Cash.Proof.azr ℝ q3 q592)
                          have q603 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q602 (@RankCircuits.Cash.Proof.aj ℝ q3 q335 q592)
                          have q604 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q228 (⟨8, 0, 624⟩) (⟨0, 8, 624⟩) rfl
                          have q605 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 8, 624⟩ q228) q574 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 624⟩ q228) RankCircuits.Cash.Proof.z q574 q604
                            (@RankCircuits.Cash.Proof.azl ℝ q3 q574)
                          let q606 := RankCircuits.Cash.Proof.node q335 q592
                          have q607 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q603 q605 (@RankCircuits.Cash.Proof.aj ℝ q3 q606 q574)
                          have q608 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q225 (⟨0, 16, 624⟩) (⟨16, 0, 624⟩) rfl
                          have q609 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q277 (⟨0, 1, 624⟩) (⟨1, 0, 624⟩) rfl
                          have q610 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q225) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 624⟩ q277) q533 q512 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q608 q609 q113
                          let q611 := RankCircuits.Cash.Proof.node q606 q574
                          have q612 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q610 q607 (@RankCircuits.Cash.Proof.azl ℝ q3 q611)
                          have q613 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q539 q595) q597 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 16, 624⟩ q225)
                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 624⟩ q277)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2499⟩ q255) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 624⟩ q228))) q611
                            (RankCircuits.Cash.Proof.node q611 q597) q612 (@RankCircuits.Cash.Proof.aj ℝ q3 q611 q597)
                          have q615 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q294 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q616 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q294 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q617 := @RankCircuits.Cash.Proof.left1 ℝ _ q547 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q294) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q294) RankCircuits.Cash.Proof.z q547 q616
                            (@RankCircuits.Cash.Proof.azr ℝ q3 q547)
                          have q618 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q297 q550 q380 q615 q617
                          have q619 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q618)
                          have q620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 624⟩) (⟨32, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q546) rfl
                          have q621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 624⟩) (⟨0, 64, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q294) rfl
                          let q622 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 624⟩ q546
                          let q623 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 624⟩ q294
                          have q624 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q620 q621 (@RankCircuits.Cash.Proof.aj ℝ q3 q622 q623)
                          have q625 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q460 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q626 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q460 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q627 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q626 q437
                          have q628 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q457 q432 q349 q625 q627
                          have q629 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q436 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q630 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q626 q629 q113
                          have q631 := RankCircuits.Cash.L.negD _ _ 4 q630 (RankCircuits.Cash.L.packD _ _ q628)
                          have q632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q460) rfl
                          have q633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q436) rfl
                          have q634 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q632 q633 (@RankCircuits.Cash.Proof.aj ℝ _ q461 _)
                          have q635 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q219 q634 q631
                          have q636 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q461 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q436)) RankCircuits.Cash.Proof.Kind.eq q635
                          have q637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 4999⟩) (⟨0, 1, 4999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q460) rfl
                          have q638 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 4999⟩) (⟨1, 0, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q436) rfl
                          have q639 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q637 q638 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q640 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q619 q624) (RankCircuits.Cash.Proof.heqMul _ _ _ q636 q639) (@RankCircuits.Cash.Proof.left1 ℝ _ q622 q623 _ _ _
                            (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q623 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q623 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q622 _))
                          have q643 := fun (q641 : RankCircuits.Cash.L.D q442 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q432 q342 q434 q438 _ _ 6 1 (RankCircuits.Cash.L.refute _ _ q406)
                            (@RankCircuits.Cash.L.topD ℝ q3 q339) q431 (@RankCircuits.Cash.L.negD ℝ _ q442 _ 2 q441 q641) rfl
                          have q644 := @RankCircuits.Cash.L.unpackD ℝ q3 q442 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q643)
                          have q645 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q340) rfl
                          have q646 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q436) rfl
                          have q647 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q645 q646 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q648 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q644 q454 q647
                          have q649 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q311
                          have q650 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q308
                          let q651 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q311) 1 RankCircuits.Cash.Proof.eps
                          have q652 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q651 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q653 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q651 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q654 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q308) 1 RankCircuits.Cash.Proof.eps
                          have q655 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q654)
                          have q656 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q653 q655
                          have q657 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q649 q650 q309 q652 q656
                          have q658 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q654 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q659 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q651) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q654) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q651) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q654) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q653 q658 q113
                          have q660 := RankCircuits.Cash.L.negD _ _ 4 q659 (RankCircuits.Cash.L.packD _ _ q657)
                          have q661 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q651) (@Eq.refl Bool true)
                          have q662 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q654) (@Eq.refl Bool true)
                          let q663 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q651
                          let q664 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q654
                          have q665 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q661 q662 (@RankCircuits.Cash.Proof.aj ℝ q3 q663 q664)
                          have q666 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q219 q665 q660
                          have q667 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q663 q664) RankCircuits.Cash.Proof.Kind.eq q666
                          have q668 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 624⟩) (⟨0, 256, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q651) rfl
                          have q669 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 624⟩) (⟨128, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q654) rfl
                          let q670 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 624⟩ q651
                          have q671 := @RankCircuits.Cash.Proof.aj ℝ q3 q670 (RankCircuits.Cash.Proof.leaf ⟨128, 0, 624⟩ q654)
                          have q672 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q668 q669 q671
                          have q673 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q648 (RankCircuits.Cash.Proof.heqMul _ _ _ q667 q672) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                            (@RankCircuits.Cash.Proof.right0 ℝ _ q670 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q670) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q674 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q654 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q675 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q654 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q676 := @RankCircuits.Cash.Proof.left1 ℝ _ q292 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q654) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q654) RankCircuits.Cash.Proof.z q292 q675
                            (@RankCircuits.Cash.Proof.azr ℝ q3 q292)
                          have q677 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q650 q296 q306 q674 q676
                          have q678 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q677)
                          have q679 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 624⟩) (⟨64, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q291) rfl
                          have q680 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 624⟩) (⟨0, 128, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q654) rfl
                          let q681 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 624⟩ q291
                          have q682 := @RankCircuits.Cash.Proof.aj ℝ q3 q681 (RankCircuits.Cash.Proof.leaf ⟨0, 128, 624⟩ q654)
                          have q683 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q679 q680 q682
                          have q684 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q673 (RankCircuits.Cash.Proof.heqMul _ _ _ q678 q683) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q681 _ _ _ _
                            (@RankCircuits.Cash.Proof.ajs ℝ _ _ q681) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q654 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          let q685 := RankCircuits.Cash.Proof.node q681 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9999⟩ q340)
                          have q686 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q436 (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                          have q687 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 9999⟩ q436) q670 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9999⟩ q436) RankCircuits.Cash.Proof.z q670 q686
                            (@RankCircuits.Cash.Proof.azl ℝ q3 q670)
                          let q688 := RankCircuits.Cash.Proof.node q623 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 4999⟩ q460)
                          have q689 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q687 (@RankCircuits.Cash.Proof.aj ℝ q3 q688 q670)
                          have q690 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q685 q622) (RankCircuits.Cash.Proof.node q688 q670)
                          have q691 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q622 q685) q689 q690
                          have q692 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q640 q684 q691
                          have q693 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q363
                          have q694 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q480 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q695 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q480 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q696 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q363) 1 RankCircuits.Cash.Proof.eps
                          have q697 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q696)
                          have q698 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q695 q697
                          have q699 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q477 q693 q365 q694 q698
                          have q700 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q696 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q701 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q480) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q696) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q480) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q696) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q695 q700 q113
                          have q702 := RankCircuits.Cash.L.negD _ _ 4 q701 (RankCircuits.Cash.L.packD _ _ q699)
                          have q703 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q480) rfl
                          have q704 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q696) (@Eq.refl Bool true)
                          let q705 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q696
                          have q706 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q703 q704 (@RankCircuits.Cash.Proof.aj ℝ q3 q481 q705)
                          have q707 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q219 q706 q702
                          have q708 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q481 q705) RankCircuits.Cash.Proof.Kind.eq q707
                          have q709 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 624⟩) (⟨0, 4, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q480) rfl
                          have q710 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 624⟩) (⟨2, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q696) rfl
                          let q711 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 624⟩ q480
                          have q712 := @RankCircuits.Cash.Proof.aj ℝ q3 q711 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 624⟩ q696)
                          have q713 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q709 q710 q712
                          have q714 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q696 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q715 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q696 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q716 := @RankCircuits.Cash.Proof.left1 ℝ _ q500 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q696) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q696) RankCircuits.Cash.Proof.z q500 q715
                            (@RankCircuits.Cash.Proof.azr ℝ q3 q500)
                          have q717 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q693 q499 q361 q714 q716
                          have q718 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q717)
                          have q719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 624⟩) (⟨1, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q497) rfl
                          have q720 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 624⟩) (⟨0, 2, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q696) rfl
                          let q721 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 624⟩ q497
                          have q722 := @RankCircuits.Cash.Proof.aj ℝ q3 q721 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 624⟩ q696)
                          have q723 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q719 q720 q722
                          have q724 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q708 q713) (RankCircuits.Cash.Proof.heqMul _ _ _ q718 q723) (@RankCircuits.Cash.Proof.right1 ℝ _ q721 _ _ q711 _
                            (@RankCircuits.Cash.Proof.left1 ℝ _ q711 _ _ _ q711 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q696 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q711)) (@RankCircuits.Cash.Proof.aj ℝ _ q721 q711))
                          have q725 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q726 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q727 := @RankCircuits.Cash.Proof.left1 ℝ _ q663 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q7) RankCircuits.Cash.Proof.z q663 q726
                            (@RankCircuits.Cash.Proof.azr ℝ q3 q663)
                          have q728 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q9 q649 q312 q725 q727
                          have q729 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q728)
                          have q730 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 624⟩) (⟨256, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q651) rfl
                          have q731 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 624⟩) (⟨0, 512, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                          let q732 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 624⟩ q7
                          have q733 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨256, 0, 624⟩ q651) q732
                          have q734 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q730 q731 q733
                          have q735 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q724 (RankCircuits.Cash.Proof.heqMul _ _ _ q729 q734) (@RankCircuits.Cash.Proof.left1 ℝ _ q721 q711 _ _ _
                            (@RankCircuits.Cash.Proof.right1 ℝ _ _ q732 q711 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q711 q732) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q721 _))
                          have q736 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q548 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q737 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q548 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q738 := @RankCircuits.Cash.Proof.left1 ℝ _ q521 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q548) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q548) RankCircuits.Cash.Proof.z q521 q737
                            (@RankCircuits.Cash.Proof.azr ℝ q3 q521)
                          have q739 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q551 q520 q374 q736 q738
                          have q740 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q739)
                          have q741 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 624⟩) (⟨16, 0, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q518) rfl
                          have q742 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 624⟩) (⟨0, 32, 624⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q548) rfl
                          let q743 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 624⟩ q518
                          let q744 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 624⟩ q548
                          have q745 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q741 q742 (@RankCircuits.Cash.Proof.aj ℝ q3 q743 q744)
                          have q746 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q735 (RankCircuits.Cash.Proof.heqMul _ _ _ q740 q745) (@RankCircuits.Cash.Proof.both ℝ _ q721 _ q743 q744 _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ q721 q743) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q744 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q744) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          let q747 := RankCircuits.Cash.Proof.node q721 q743
                          let q748 := RankCircuits.Cash.Proof.node q747 q622
                          have q749 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q622 q747) (@RankCircuits.Cash.Proof.aj ℝ q3 q685 q748)
                          have q750 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q651 (⟨0, 256, 624⟩) (⟨256, 0, 624⟩) rfl
                          have q751 := @RankCircuits.Cash.Proof.left1 ℝ _ q688 q670 (RankCircuits.Cash.Proof.leaf ⟨256, 0, 624⟩ q651) RankCircuits.Cash.Proof.z q688 q750 (@RankCircuits.Cash.Proof.azr ℝ q3 q688)
                          let q752 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q711 q732) q744
                          have q753 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q751 (@RankCircuits.Cash.Proof.aj ℝ q3 q688 q752)
                          have q754 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q685 q748) (RankCircuits.Cash.Proof.node q688 q752)
                          have q755 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q749 q753 q754
                          have q756 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q692 q746 q755
                          have q757 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q497 (⟨0, 1, 624⟩) (⟨1, 0, 624⟩) rfl
                          have q758 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q518 (⟨0, 16, 624⟩) (⟨16, 0, 624⟩) rfl
                          have q759 := @RankCircuits.Cash.Proof.both ℝ _ q513 q534 q721 q743 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q757 q758 q113
                          have q760 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q546 (⟨0, 32, 624⟩) (⟨32, 0, 624⟩) rfl
                          have q761 := @RankCircuits.Cash.Proof.both ℝ _ q540 q571 q747 q622 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q759 q760 q113
                          have q762 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q291 (⟨0, 64, 624⟩) (⟨64, 0, 624⟩) rfl
                          have q763 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q340 (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
                          have q764 := @RankCircuits.Cash.Proof.both ℝ _ q335 q592 q681 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9999⟩ q340) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q762 q763 q113
                          have q765 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q764 q761 q113
                          have q766 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q294 (⟨64, 0, 624⟩) (⟨0, 64, 624⟩) rfl
                          have q767 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q460 (⟨1, 0, 4999⟩) (⟨0, 1, 4999⟩) rfl
                          have q768 := @RankCircuits.Cash.Proof.both ℝ _ q332 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 4999⟩ q460) q623 (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 4999⟩ q460) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q766 q767 q113
                          have q769 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q480 (⟨4, 0, 624⟩) (⟨0, 4, 624⟩) rfl
                          have q770 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 113, 624⟩) (⟨0, 512, 624⟩) (⟨0, 1, 0⟩) rfl
                          have q771 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q769 q770 (@RankCircuits.Cash.Proof.azl ℝ q3 q200)
                          have q772 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q548 (⟨32, 0, 624⟩) (⟨0, 32, 624⟩) rfl
                          have q773 := @RankCircuits.Cash.Proof.both ℝ _ q587 q569 (RankCircuits.Cash.Proof.node q711 q732) q744 q200 RankCircuits.Cash.Proof.z q200 q771 q772 (@RankCircuits.Cash.Proof.azr ℝ q3 q200)
                          have q774 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q768 q773 (@RankCircuits.Cash.Proof.azl ℝ q3 q200)
                          have q775 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q765 q774 (@RankCircuits.Cash.Proof.azl ℝ q3 q200)
                          have q778 := fun (q1 : ¬1 ≤ p.L) => have q448 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _)
                            (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q339 _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 p.L) q429) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                            have q449 := (RankCircuits.Cash.L.negD _ _ 1 q447 (RankCircuits.Cash.L.packD _ _ q448) :); have q451 := (fun (q338 : RankCircuits.Cash.L.D q341 5) =>
                            RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q342 q10 q343 (@RankCircuits.Cash.Proof.azr ℝ q3 q341) _ _ 2 _ (RankCircuits.Cash.L.refute _ _ q445) q446 q449 q338 rfl :);
                            have q452 := (RankCircuits.Cash.L.negD _ _ _ q439 (RankCircuits.Cash.L.refute _ _ q451) :); have q453 := (@RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q340) RankCircuits.Cash.Proof.Kind.gt q452 :); have q456 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q453 q454 q455 :);
                            have q475 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q456 (RankCircuits.Cash.Proof.heqMul _ _ _ q471 q474) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q476 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
                            (RankCircuits.Cash.Proof.heqMul _ _ _ q328 q337) q475 (@RankCircuits.Cash.Proof.both ℝ _ q335 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q335 _) (@RankCircuits.Cash.Proof.left0 ℝ _ q332 q333 _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ q332 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q333)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                            have q600 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q476 q582 q599 :);
                            have q614 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q288 q600 q613 :);
                            have q776 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q614 q756 q775 :);
                            have q777 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q218 q776 q198 :); (RankCircuits.Cash.Proof.hfalse q777 :)
                          exact Classical.byContradiction q778)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := p.L⁻¹
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q5
   let q7 := RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps
   have q8 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q6 q8
   have q10 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 a
   have q13 := fun (q11 : 0 < p.L⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ _ _ _ _
     (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q11
   have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q15
   let q17 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q16 (@RankCircuits.Cash.Proof.azl ℝ q4 q17)
   have q20 := fun (q14 : p.L ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q18 q14
   have q21 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 p.L)
   have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := fun (q22 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q17) => have q24 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) q10 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.azl ℝ _ _))) q23 :); (RankCircuits.Cash.Proof.hfalse q24 :)
   have q26 := Or.resolve_right (Or.imp q13 q20 (And.left (And.right q21))) q25
   let q27 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q27) rfl
   have q29 := RankCircuits.Cash.Proof.preL p.L _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q27)
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   let q31 := RankCircuits.Cash.Proof.pre p.L 1 q27
   have q32 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
   have q33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q32
   have q34 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q10 q26 q33
   have q35 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
   have q36 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15, 0, 0⟩) rfl
   have q37 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
   have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15, 0, 0⟩) (⟨15, 0, 0⟩) q37 rfl
   have q39 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q35 q36 q38
   have q40 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Stage.height p))
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q7) rfl
   have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 16) (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q41
   have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 (RankCircuits.Cash.Proof.normNeg _ _ _ q42 q43) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q45 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q44 (And.left (Stage.height_rule p))
   have q46 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q39 q45 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q47 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) q37 rfl
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
   have q50 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q7)
   have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q48 q49 q50
   have q52 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q10 q47 q51
   have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨15, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 1, 0⟩) rfl
   let q55 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.height p)) 1 RankCircuits.Cash.Proof.eps
   let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q57 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q56
   let q58 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q56
   have q59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q54 q57) q53 (@RankCircuits.Cash.Proof.azr ℝ q4 q58)
   have q60 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 q52 q59
   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
   have q62 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q55)
   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   let q64 := RankCircuits.Cash.Proof.pre q2 1 q55
   let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64
   have q66 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27) q65
   have q67 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q61 q63 q66
   have q68 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 q60 q67
   have q69 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨13, 0, 1⟩) rfl
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13, 0, 1⟩) (⟨13, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q64) (@Eq.refl Bool true)
   have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13, 0, 1⟩) (⟨0, 13, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
   have q72 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨13, 0, 1⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨0, 13, 1⟩ q27)
   have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q72
   have q74 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q68 q69 q73
   have q75 := RankCircuits.Cash.Proof.preR p.L _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q27)
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) q75 rfl
   let q77 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q31
   have q78 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q63 q76 (@RankCircuits.Cash.Proof.aj ℝ q4 q65 q77)
   have q79 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q26 q45 q78
   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q37 rfl
   have q81 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q80
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
   have q83 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q81 q82
   have q84 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 q2 2) q83
   have q85 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q84 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q86 := @RankCircuits.Cash.Proof.ajs ℝ q4 q56 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q87 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 q6 q86
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q37 rfl
   have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q55) rfl
   have q90 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q88 q89 q57
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q62 rfl
   let q93 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q64
   have q94 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q27) q93
   have q95 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q91 q92 q94
   have q96 := @RankCircuits.Cash.Proof.aj ℝ q4 q58 (RankCircuits.Cash.Proof.node q93 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q27))
   have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q95 q96
   have q98 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q85 q87 q97
   have q99 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
   have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q99
   have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q64 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q27 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q105 := @RankCircuits.Cash.Proof.both ℝ _ q93 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q27) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q64) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 1⟩ q27) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q103 q104 q99
   have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q102 q105 q99
   have q107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 (RankCircuits.Cash.Proof.normNeg _ _ _ q98 q106) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q56 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q56 _ _ q101
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨15, 0, 0⟩) (⟨0, 15, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q64) rfl
   have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨15, 0, 0⟩) (⟨15, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
   let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 15, 1⟩ q64
   let q112 := RankCircuits.Cash.Proof.leaf ⟨15, 0, 1⟩ q27
   have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@RankCircuits.Cash.Proof.aj ℝ q4 q111 q112)
   have q114 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨15, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q111 q112)
   have q115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q38 q113 q114
   have q117 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q64 (⟨1, 0, 0⟩) (⟨0, 15, 1⟩) (⟨0, 13, 1⟩) rfl
   let q118 := RankCircuits.Cash.Proof.leaf ⟨0, 13, 1⟩ q64
   have q119 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q117 (@RankCircuits.Cash.Proof.aj ℝ q4 q118 q112)
   let q120 := RankCircuits.Cash.Proof.node q118 q112
   have q121 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨15, 0, 0⟩ RankCircuits.Cash.Proof.eps) q120
   have q122 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q119 q121
   have q123 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨15, 0, 0⟩ RankCircuits.Cash.Proof.eps) q120) q77
   have q124 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q122 q123
   have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q64 (⟨13, 0, 1⟩) (⟨0, 13, 1⟩) rfl
   have q127 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q27 (⟨0, 13, 1⟩) (⟨15, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   let q128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   have q129 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q126 q127 (@RankCircuits.Cash.Proof.azl ℝ q4 q128)
   have q130 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨15, 0, 0⟩ RankCircuits.Cash.Proof.eps) q128
   have q131 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q129 q130
   have q132 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨15, 0, 0⟩ RankCircuits.Cash.Proof.eps) q128) q77
   have q133 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q131 q132
   have q137 := fun (q135 : p.L = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q18 q135
   have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q140 := RankCircuits.Cash.Proof.invOther _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2)
   have q141 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 p.L) q140 q30
   let q142 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   have q143 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q142
   have q144 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q141 q139) q143
   have q146 := fun (q138 : p.L * p.L⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q144 q138
   have q147 := Or.imp q137 q146 (And.right (And.right (And.right q21)))
   have q150 := fun (q148 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q17) => have q149 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q148 (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ _ _ q35 q10
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.azl ℝ _ _))) q23 :); (RankCircuits.Cash.Proof.hfalse q149 :)
   have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 15, 0⟩) (⟨0, 15, 0⟩) q37 rfl
   have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 15, 0⟩) (⟨15, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q31) (@Eq.refl Bool true)
   have q153 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 15, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨15, 0, 0⟩ q31)
   have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q151 q152 q153
   have q155 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q147 q150) q154
   have q156 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨15, 0, 0⟩) (⟨0, 15, 0⟩) rfl
   have q157 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q156 (@RankCircuits.Cash.Proof.azl ℝ q4 q128)
   have q158 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q31 (⟨0, 16, 0⟩) (⟨15, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q159 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨15, 0, 0⟩ RankCircuits.Cash.Proof.eps) q128) q77 (RankCircuits.Cash.Proof.leaf ⟨0, 15, 0⟩ RankCircuits.Cash.Proof.eps)
     (RankCircuits.Cash.Proof.leaf ⟨15, 0, 0⟩ q31) q128 q142 (RankCircuits.Cash.Proof.node q128 q142) q157 q158 (@RankCircuits.Cash.Proof.aj ℝ q4 q128 q142)
   have q162 := fun (q1 : ¬Nat.cast (Stage.height p) ≤ (1 + q2 / 2) * (Nat.cast (Stage.height p) - 1)) => have q108 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q107
     (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q116 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q108 q36 q115 :);
     have q125 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q79 q116 q124 :);
     have q134 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q74 q125 q133 :); have q160 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q134 q155 q159 :);
     have q161 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q34 q160 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q128 q142 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q27 _ _
     (@Eq.refl Bool true)) q139 q99) :); (RankCircuits.Cash.Proof.hfalse q161 :)
   exact Classical.byContradiction q162)

end Slot
end OAI.NumberTheory.EllipticRank.Geo
