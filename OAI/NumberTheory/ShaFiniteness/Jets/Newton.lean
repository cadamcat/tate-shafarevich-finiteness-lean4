-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Coordinates
public import OAI.NumberTheory.ShaFiniteness.Jets.Interpolation
public import OAI.NumberTheory.ShaFiniteness.Jets.Based

/-!

Approximate a regular bounded function in the coordinate by a
polynomial with coefficients simultaneously in the field of
definition and in the local integers. Use finite interpolation
with multiplicities throughout (instead of convergent power
series).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter Polynomial Classical

variable {E : Geo} {K : Amb} {p : Nat.Primes} {e : ℂ ≃+* Cp p}
    {P Q : Pt} {f g : FF E}

namespace Disk

variable {D : Disk E (World.fin e)}

structure Clean (D : Disk E (World.fin e)) (K : Amb) (f : FF E) : Prop where
  based : f.Based K
  holds : D.Holds f 1

lemma Clean.reg (h : D.Clean K f) (hp : P ∈ D) : f.Reg P := h.holds.reg hp

lemma Clean.le (h : D.Clean K f) (hp : P ∈ D) : (World.fin e).v (f.eval P) ≤ 1 := h.holds.le hp

lemma Clean.eval (h : D.Clean K f) (hp : P ∈ D) (hP : P ∈ Defined E K) :
    f.eval P ∈ slice K e := ⟨h.based.eval hP, h.le hp⟩

lemma clean_constant {c} (hc : c ∈ slice K e) : D.Clean K (constant c) :=
  ⟨based_constant hc.1, holds_constant hc.2⟩

lemma Clean.sub (h : D.Clean K f) (k : D.Clean K g) : D.Clean K (f-g) :=
  ⟨h.based.sub k.based, (h.holds.sub k.holds).mono (by simp)⟩

lemma Clean.mul (h : D.Clean K f) (k : D.Clean K g) : D.Clean K (f*g) :=
  ⟨h.based.mul k.based, (h.holds.mul k.holds).mono (by simp)⟩

lemma clean_zero : D.Clean K 0 := by simpa using clean_constant (zero_mem _)

lemma Clean.neg (h : D.Clean K f) : D.Clean K (-f) := by simpa using clean_zero.sub h

def algebra (D : Disk E (World.fin e)) (K : Amb) : Subring (FF E) where
  carrier := Set.ofPred (D.Clean K)
  mul_mem' := Clean.mul
  one_mem' := show D.Clean K 1 by simpa using clean_constant (one_mem _)
  add_mem' := fun h k => by rw [← sub_neg_eq_add]; exact Clean.sub h (Clean.neg k)
  neg_mem' := Clean.neg
  zero_mem' := clean_zero

def read {R : Type*} [CommRing R] [Algebra ℂ R] (hp : P ∈ D)
    (A : Read E P R) : D.algebra K →+* R where
  toFun x := A.get x.val
  map_mul' x y := A.mul (Clean.reg x.property hp) (Clean.reg y.property hp)
  map_add' x y := A.add (Clean.reg x.property hp) (Clean.reg y.property hp)
  map_zero' := A.zero
  map_one' := A.one

def residue (E : Geo) (e : ℂ ≃+* Cp p) (P : Pt) : Disk E (.fin e) :=
  ⟨P,1,one_pos,by simp⟩

end Disk

/-- Residue disk with a shifted x coordinate. -/
structure Dial (E : Geo) (K : Amb) (e : ℂ ≃+* Cp p) where
  good : E.Good p
  center : Pt
  a : Pt
  defined : a ∈ Defined E K
  far : E.rho (.fin e) ((center+a)+(center+a)) = 1

namespace Dial

variable (L : Dial E K e)

def disk := Disk.residue E e L.center

lemma mem : L.center ∈ L.disk := L.disk.mem

lemma near (hp : P ∈ L.disk) : E.rho (World.fin e) (P-L.center) < 1 := hp

lemma sum_far (hp : P ∈ L.disk) (hq : Q ∈ L.disk) :
    E.rho (World.fin e) ((P+L.a)+(Q+L.a)) = 1 := by
  rw [show (P+L.a)+(Q+L.a) =
    ((L.center+L.a)+(L.center+L.a)) + ((P-L.center)+(Q-L.center)) by abel]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := L.center + L.a + (L.center + L.a)
   let q3 := P - L.center + (Q - L.center)
   let q4 := Model.rho E.toModel (World.fin e) (q2 + q3)
   let q5 := Real.log q4
   let q6 := Tropic.Step.one Mist.kit
   let q7 := Tropic.Op.sub Mist.kit q5 (Real.log q6)
   let q8 := Model.rho E.toModel (World.fin e) q2
   let q9 := Model.rho E.toModel (World.fin e) q3
   let q10 := Tropic.Op.sup Mist.kit q4 q9
   let q11 := Real.log q10
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 := World.loss (World.fin e) 2
   let q14 := Tropic.Op.mul Mist.kit q13 q10
   let q15 := Model.rho E.toModel (World.fin e) (Q - L.center)
   let q16 := Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q15)
   let q17 := Model.rho E.toModel (World.fin e) (P - L.center)
   let q18 := Tropic.Op.sup Mist.kit q17 q15
   let q19 := Real.log q18
   let q20 := Tropic.Op.mul Mist.kit q13 q18
   let q21 := Real.log q17
   let q22 := Tropic.Op.sub Mist.kit (Real.log q6) q21
   let q23 : (Tropic.Basis Mist.kit) := { base := 43, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q7) (Tropic.fork Mist.kit 1 (fun h => Real.log q6) fun h => q5))
                                            (Tropic.fork Mist.kit 3 (fun h => Real.log q8) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit q11 q5) fun h => q11))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h =>
                                            Real.log q13) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q13) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) q11) (Real.log q14)))
                                            (Tropic.fork Mist.kit 9 (fun h => Real.log q14) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q14)) fun h => q16)))) (Tropic.fork Mist.kit 17
     (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => Real.log q15) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit q11 (Real.log q9)) fun h => Real.log q9)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit q19
     (Real.log q15)) (Tropic.fork Mist.kit 16 (fun h => q19) fun h => Tropic.Op.add Mist.kit (Real.log q13) q19))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q13) q19) (Real.log q20)) (Tropic.fork Mist.kit 19 (fun h => Real.log q20) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q20))) (Tropic.fork Mist.kit 21 (fun h => q22) (Tropic.fork Mist.kit 22 (fun h => q21)
     fun h => Tropic.Op.sub Mist.kit q19 q21)))) }
   have q24 := Tropic.spot_intro Mist.kit q23 3 (Real.log q8) 43 rfl rfl
   have q25 := Tropic.spot_intro Mist.kit q23 1 (Real.log q6) 43 rfl rfl
   have q26 := Tropic.Lin.req _ _ _ _ q24 _ _ q25 (Mist.Rule.eq_log _ q6 (@far p E K e L))
   have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q23 4 _ 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q23 2 q5 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q23 5 q11 43 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q5)
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q23 0 q7 43 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro Mist.kit q23 2 q5 43 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q6))
   have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 6 _ 43 rfl rfl) q11 _ (Tropic.spot_intro Mist.kit q23 5 q11 43 rfl rfl) _ _ (@Tropic.spot_intro _ q23 7 _ 43 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q23 9 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q23 7 _ 43 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q31 := Tropic.spot_intro Mist.kit q23 6 (Real.log q13) 43 rfl rfl
   have q32 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) 2
   have q33 := Tropic.Lin.req _ _ _ _ q31 _ _ q25 (Mist.Rule.eq_log _ q6 q32)
   have q34 := Tropic.spot_intro Mist.kit q23 10 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q14)) 43 rfl rfl
   have q35 := Tropic.spot_intro Mist.kit q23 9 (Real.log q14) 43 rfl rfl
   have q36 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q14)
   have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q24 q36) _ (Tropic.Lin.rzNeg _ _ _ q33)
   have q38 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q37)
   have q39 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
   have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q25 q39)
   have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q23 21 q22 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q23 22 q21 43 rfl rfl) _ _ q25 (Tropic.Op.subRow Mist.kit (Real.log q6) q21)
   have q43 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzNeg _ _ _ q42)
   have q44 := Tropic.spot_intro Mist.kit q23 13 (Tropic.Op.sub Mist.kit q11 (Real.log q9)) 43 rfl rfl
   have q45 := Tropic.spot_intro Mist.kit q23 14 (Real.log q9) 43 rfl rfl
   have q46 := Tropic.Lin.radd _ _ _ _ q44 _ _ q45 _ _ (Tropic.spot_intro Mist.kit q23 5 q11 43 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log q9))
   have q47 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q30)
   have q48 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) 2
   have q49 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q23 23 _ 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q23 22 q21 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q23 16 q19 43 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q21)
   have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q24 q36) _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49)
   have q51 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 18 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q23 19 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q23 17 _ 43 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q52 := Tropic.spot_intro Mist.kit q23 20 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q20)) 43 rfl rfl
   have q53 := Tropic.spot_intro Mist.kit q23 19 (Real.log q20) 43 rfl rfl
   have q54 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q20)
   have q55 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.radd _ _ _ _ q52 _ _ q53 _ _ q45 q54)
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q23 _ _ q31 q19 _ (Tropic.spot_intro Mist.kit q23 16 q19 43 rfl rfl) _ _ (@Tropic.spot_intro _ q23 17 _ 43 rfl rfl) rfl) _ q55
   have q57 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q56)
   have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q25 q39) 2
   have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q57) _ q58
   have q65 := fun (q63 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q15)) => @Iff.mp (q15 < 1) _ (Tropic.Op.ltNot Mist.kit q15 q6) (near _ hq) (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q15) q63)
   have q66 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q14)) (Tropic.Op.leSub Mist.kit q8 q14) (@And.left _ _ (@And.right _ _ (@Model.rho_add_rules _ _ q2 q3)))
   have q67 := Mist.Rule.bridge_nn q10 q9 false (Tropic.Op.maxY Mist.kit q4 q9) (@And.left _ _ (@Model.rho_basic _ _ q3))
   have q71 := fun (q62 : Tropic.Good Mist.kit false false q13) => have q68 := (Tropic.Step.prod_sign _ _ q10 q14 rfl _ false (Tropic.Step.of_zero Mist.kit q13 true q62) q67 :); have q69 := (@Iff.mp (Tropic.Good Mist.kit true true q8)
     (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ q6 true (@far p E K e L)) (Mist.Rule.bridge_nn q8 q14 true q66 q68) :); (Mist.Rule.bridge_pn q6 q15 false q65 (@And.left _ _ (@Model.rho_basic _ _ _)) q69 :)
   let q74 := Model.rho E.toModel (World.fin e) L.a
   have q75 := @Iff.mp (q74 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q74 q6)) (Tropic.Op.leSub Mist.kit q74 q6) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
   have q77 := fun (q73 : ¬Tropic.Good Mist.kit true false q6) => Mist.Rule.bridge_np q74 q6 true q75 q73 (@And.left _ _ (@Model.rho_basic _ _ _))
   have q78 := @Iff.mpr (Tropic.Good Mist.kit true false q13) (Tropic.Good Mist.kit true false q6) (Mist.Rule.eq_sign _ q6 false q32) (byContradiction q77)
   have q82 := fun (q72 : Tropic.Good Mist.kit false false q10) => have q79 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ q78 (Tropic.Step.of_zero _ _ true q72) :); have q80 := (@Iff.mp (Tropic.Good Mist.kit true true q8)
     (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ q6 true (@far p E K e L)) (Mist.Rule.bridge_nn q8 q14 true q66 q79) :); (Mist.Rule.bridge_pn q6 q15 false q65 (@And.left _ _ (@Model.rho_basic _ _ _)) q80 :)
   have q83 := Tropic.Step.prod_nz Mist.kit q13 q10 q14 (@Eq.refl ℝ q14) q71 q82
   have q84 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) q11) (Real.log q14)) false (Mist.Rule.log_mul _ _ _ rfl q83)
   have q85 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro _ q23 8 _ 43 rfl rfl) q84
   have q89 := fun (q87 : Tropic.Good Mist.kit true true q8) => Mist.Rule.bridge_pn q6 q15 false q65 (@And.left _ _ (@Model.rho_basic _ _ _)) (@Iff.mp _ _ (Mist.Rule.eq_sign _ q6 true (@far p E K e L)) q87)
   have q90 := Tropic.Lin.ofGood _ _ true q22 true _ _ q34 (Mist.Rule.bridge_lr q8 q14 false q66 q89)
   have q92 := Tropic.spot_intro Mist.kit q23 12 (Real.log q15) 43 rfl rfl
   have q93 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q15)
   have q94 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q23 11 q16 43 rfl rfl) _ _ q92 _ _ q25 q93
   have q95 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzNeg _ _ _ q94)
   have q96 := Tropic.Lin.rzPlus _ _ _ q95 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q30)
   have q97 := Tropic.spot_intro Mist.kit q23 15 (Tropic.Op.sub Mist.kit q19 (Real.log q15)) 43 rfl rfl
   have q98 := Tropic.Lin.radd _ _ _ _ q97 _ _ q92 _ _ (Tropic.spot_intro Mist.kit q23 16 q19 43 rfl rfl) (Tropic.Op.subRow Mist.kit q19 (Real.log q15))
   have q99 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q24 q36) _ (Tropic.Lin.rzPlus _ _ _ q48 _ q98)
   have q100 := Tropic.Lin.rzPlus _ _ _ q96 _ (Tropic.Lin.rzPlus _ _ _ q99 _ q56)
   have q101 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q25 q39) 2
   have q102 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q100) _ q101
   have q106 := Tropic.Lin.ofGood _ _ true q16 true _ _ q34 (Mist.Rule.bridge_lr q8 q14 false q66 q89)
   have q145 := fun (q143 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q17)) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot Mist.kit q17 q6) (near _ hp) (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q17) q143)
   have q155 := fun (q41 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q10 q4)) => have q60 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q4 q9 q41) :); have q61 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q11 (Real.log q9)) true q60 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q44 q61) (Tropic.Pack.spot (Nat.pow 43 8)) q85 :);
     have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (@Tropic.Lin.ofGood _ q23 _ q16 _ _ _ q44 q61) (Tropic.Pack.spot (Nat.pow 43 8)) (@Tropic.Lin.ofGood _ q23 _ q16 _ _ _
     (@Tropic.spot_intro _ q23 8 _ 43 rfl rfl) q84) :); have q111 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q4 q9 q41) :); have q115 := (fun (q108 : Tropic.Good Mist.kit false false q18) =>
     have q109 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ q78 (Tropic.Step.of_zero _ _ true q108) :); have q110 := (Mist.Rule.bridge_nn q9 q20 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q9 q20) (@And.left _ _
     (@Model.rho_add_rules _ _ _ _))) q109 :); have q112 := (Tropic.Step.prod_sign _ _ q10 q14 rfl _ true q78 (Mist.Rule.bridge_nn q10 q9 true q111 q110) :); have q113 := (@Iff.mp (Tropic.Good Mist.kit true true q8)
     (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ q6 true (@far p E K e L)) (Mist.Rule.bridge_nn q8 q14 true q66 q112) :); (Mist.Rule.bridge_pn q6 q15 false q65 (@And.left _ _ (@Model.rho_basic _ _ _)) q113 :) :);
     have q116 := (Tropic.Step.prod_nz Mist.kit q13 q18 q20 (@Eq.refl ℝ q20) q71 q115 :); have q117 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) q19) (Real.log q20)) false
     (Mist.Rule.log_mul _ _ _ rfl q116) :); have q118 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro _ q23 18 _ 43 rfl rfl) q117 :); have q123 := (fun (q119 : Tropic.Good Mist.kit true true q9) =>
     have q120 := (Tropic.Step.prod_sign _ _ q10 q14 rfl _ true q78 (Mist.Rule.bridge_nn q10 q9 true q111 q119) :); have q121 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ q6 true
     (@far p E K e L)) (Mist.Rule.bridge_nn q8 q14 true q66 q120) :); (Mist.Rule.bridge_pn q6 q15 false q65 (@And.left _ _ (@Model.rho_basic _ _ _)) q121 :) :); have q124 := (Mist.Rule.bridge_lr q9 q20 false (@Iff.mp _ _
     (@Tropic.Op.leSub _ q9 q20) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q123 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 18)) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))
     (Tropic.Lin.ofGood _ _ true q16 true _ _ q52 q124) :); have q136 := (fun (q91 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q18 q17)) => have q104 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q17 q15 q91) :);
     have q105 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q19 (Real.log q15)) true q104 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) q106 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 15))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q97 q105) :); have q126 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q102 _ q103) _ (Tropic.Lin.plus _ _ _ _ _ q107 _ q125) :); have q128 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.maxComp Mist.kit q17 q15 q91) :); have q134 := (fun (q127 : Tropic.Good Mist.kit true true q15) => have q129 := (Tropic.Step.prod_sign _ _ q18 q20 rfl _ true q78 (Mist.Rule.bridge_nn q18 q15 true q128 q127) :);
     have q130 := (Mist.Rule.bridge_nn q9 q20 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q9 q20) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q129 :); have q131 := (Tropic.Step.prod_sign _ _ q10 q14 rfl _ true q78
     (Mist.Rule.bridge_nn q10 q9 true q111 q130) :); have q132 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ q6 true (@far p E K e L)) (Mist.Rule.bridge_nn q8 q14 true q66 q131) :);
     (Mist.Rule.bridge_pn q6 q15 false q65 (@And.left _ _ (@Model.rho_basic _ _ _)) q132 :) :); (Tropic.Lin.finish Mist.kit q23 true q16 true (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro Mist.kit q23 11 q16 43 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))))) q126 0 (@Tropic.checked _ q23 _ 43 rfl rfl) (Mist.Rule.bridge_s q6 q15 false q65 q134) :) :);
     have q137 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q19 q21) true (Mist.Rule.bridge_eq _ _ (byContradiction q136)) :); have q138 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro _ q23 23 _ 43 rfl rfl) q137 :);
     have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) q90 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))) q138 :); have q140 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _
     (@Tropic.spot_intro _ q23 18 _ 43 rfl rfl) q117 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 18)) q140 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))
     (Tropic.Lin.ofGood _ _ true q22 true _ _ q52 q124) :); have q142 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q59 _ q86) _ (Tropic.Lin.plus _ _ _ _ _ q139 _ q141) :); have q147 := (Tropic.Step.of_zero _ _ true
     (byContradiction q136) :); have q153 := (fun (q146 : Tropic.Good Mist.kit true true q17) => have q148 := (Tropic.Step.prod_sign _ _ q18 q20 rfl _ true q78 (Mist.Rule.bridge_nn q18 q17 true q147 q146) :);
     have q149 := (Mist.Rule.bridge_nn q9 q20 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q9 q20) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q148 :); have q150 := (Tropic.Step.prod_sign _ _ q10 q14 rfl _ true q78
     (Mist.Rule.bridge_nn q10 q9 true q111 q149) :); have q151 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ q6 true (@far p E K e L)) (Mist.Rule.bridge_nn q8 q14 true q66 q150) :);
     (Mist.Rule.bridge_pn q6 q15 false q65 (@And.left _ _ (@Model.rho_basic _ _ _)) q151 :) :);
     (Tropic.Lin.finish Mist.kit q23 true q22 true (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.spot_intro Mist.kit q23 21 q22 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot
        (Nat.pow 43 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 43 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17)))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) 2)) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 43 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))))) q142 0 (@Tropic.checked _ q23 _ 43 rfl rfl) (Mist.Rule.bridge_s q6 q17 false q145 q153) :)
   have q156 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q11 q5) true (Mist.Rule.bridge_eq _ _ (byContradiction q155))
   have q157 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro _ q23 4 _ 43 rfl rfl) q156
   have q158 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro _ q23 8 _ 43 rfl rfl) q84
   have q159 := Tropic.Lin.ofGood _ _ true q7 true _ _ q34 (Mist.Rule.bridge_lr q8 q14 false q66 q89)
   have q160 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 8)) q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) q159
   have q161 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) q157 _ q160
   let q163 := Tropic.Op.sub Mist.kit q4 q6
   have q164 := @Iff.mp (q4 ≤ 1) (Tropic.Good Mist.kit true true q163) (Tropic.Op.leSub Mist.kit q4 q6) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
   have q168 := Tropic.Step.of_zero _ _ true (byContradiction q155)
   have q172 := fun (q167 : Tropic.Good Mist.kit true true q4) => have q169 := (Tropic.Step.prod_sign _ _ q10 q14 rfl _ true q78 (Mist.Rule.bridge_nn q10 q4 true q168 q167) :); have q170 := (@Iff.mp (Tropic.Good Mist.kit true true q8)
     (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ q6 true (@far p E K e L)) (Mist.Rule.bridge_nn q8 q14 true q66 q169) :); (Mist.Rule.bridge_pn q6 q15 false q65 (@And.left _ _ (@Model.rho_basic _ _ _)) q170 :)
   have q174 := fun (q1 : ¬q4 = 1) => have q166 := (fun (q162 : Tropic.Good Mist.kit true false q163) => have q165 := (@Iff.mpr (q4 = 1) (Tropic.Good Mist.kit false false q163) (Tropic.Op.eqSub Mist.kit q4 q6)
     (Tropic.Step.sign_zero _ _ q162 q164) :); (q1 q165 :) :); (Tropic.Lin.finish Mist.kit q23 true q7 false (Tropic.Pack.spot (Nat.pow 43 0)) (@Tropic.spot_intro _ _ 0 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 43 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 43 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 9)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 43 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q161) 0 (@Tropic.checked _ q23 _ 43 rfl rfl)
                                                                  (Mist.Rule.bridge_sr q4 q6 false q166 q172) :)
   exact byContradiction q174)

lemma rho (hp : P ∈ L.disk) : E.rho (World.fin e) (P+L.a) = 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := Model.rho E.toModel (World.fin e) (P + L.a)
                                                                     let q3 := Real.log q2
                                                                     let q4 := Tropic.Step.one Mist.kit
                                                                     let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
                                                                     let q6 := Model.rho E.toModel (World.fin e) (P + L.a + (P + L.a))
                                                                     let q7 := Real.log q6
                                                                     let q8 := Tropic.Op.sup Mist.kit q2 q2
                                                                     let q9 := Real.log q8
                                                                     let q10 := Tropic.Op.sub Mist.kit q9 q3
                                                                     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     let q12 := World.loss (World.fin e) 2
                                                                     let q13 := Tropic.Op.add Mist.kit (Real.log q12) q9
                                                                     let q14 := Tropic.Op.mul Mist.kit q12 q8
                                                                     let q15 := Real.log q14
                                                                     let q16 := Tropic.Op.sub Mist.kit q13 q15
                                                                     let q17 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4)
                                                                                                              (Tropic.fork Mist.kit 2 (fun h => q3) (Tropic.fork Mist.kit 3 (fun h => q7) fun h => q10))) (Tropic.fork Mist.kit 7
                                                                       (Tropic.fork Mist.kit 5 (fun h => q9) (Tropic.fork Mist.kit 6 (fun h => Real.log q12) fun h => q13)) (Tropic.fork Mist.kit 8 (fun h => q16) (Tropic.fork Mist.kit 9
                                                                       (fun h => q15) fun h => Tropic.Op.sub Mist.kit q7 q15))) }
                                                                     have q18 := Tropic.spot_intro Mist.kit q17 1 (Real.log q4) 25 rfl rfl
                                                                     have q19 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q17 3 q7 25 rfl rfl) _ _ q18 (Mist.Rule.eq_log _ q4 (sum_far _ hp hp))
                                                                     have q20 := Tropic.Lin.radd Mist.kit q17 q10 (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro Mist.kit q17 4 q10 25 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 25 2))
                                                                       (Tropic.spot_intro Mist.kit q17 2 q3 25 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro Mist.kit q17 5 q9 25 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q3)
                                                                     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 0 q5 25 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro Mist.kit q17 2 q3 25 rfl rfl)
                                                                       (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
                                                                     have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                                                                     have q23 := Tropic.spot_intro Mist.kit q17 6 (Real.log q12) 25 rfl rfl
                                                                     have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro Mist.kit q17 5 q9 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 7 q13 25 rfl rfl) rfl
                                                                     have q25 := Tropic.Lin.radd Mist.kit q17 q16 (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro Mist.kit q17 8 q16 25 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 25 9))
                                                                       (Tropic.spot_intro Mist.kit q17 9 q15 25 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro Mist.kit q17 7 q13 25 rfl rfl)
                                                                       (Tropic.Op.subRow Mist.kit q13 q15)
                                                                     have q26 := Tropic.Lin.rzNeg Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 25 7)))) q25
                                                                     have q27 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) 2
                                                                     have q28 := Tropic.Lin.req _ _ _ _ q23 _ _ q18 (Mist.Rule.eq_log _ q4 q27)
                                                                     have q29 := Tropic.spot_intro Mist.kit q17 10 (Tropic.Op.sub Mist.kit q7 q15) 25 rfl rfl
                                                                     have q30 := Tropic.Lin.radd _ _ _ _ q29 _ _ (Tropic.spot_intro Mist.kit q17 9 q15 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 3 q7 25 rfl rfl)
                                                                       (Tropic.Op.subRow Mist.kit q7 q15)
                                                                     have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzNeg _ _ _ q28)
                                                                     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26) _ q31
                                                                     have q33 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q32)
                                                                     have q34 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                                                     have q35 := Tropic.Lin.plus Mist.kit q17 true q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                                                                       (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 2)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6))
                                                                       (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))
                                                                       (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q34)
                                                                     have q37 := fun (q36 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 q2)) => q36 (Tropic.Op.maxComp Mist.kit q2 q2 q36)
                                                                     have q38 := Tropic.Step.of_zero Mist.kit q10 true (Mist.Rule.bridge_eq _ _ (byContradiction q37))
                                                                     have q39 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q17 4 q10 25 rfl rfl) q38
                                                                     let q42 := Tropic.Op.sub Mist.kit q2 q4
                                                                     have q43 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true q42) (Tropic.Op.leSub Mist.kit q2 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
                                                                     let q47 := Model.rho E.toModel (World.fin e) L.a
                                                                     have q48 := @Iff.mp (q47 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q47 q4)) (Tropic.Op.leSub Mist.kit q47 q4) (@And.left _ _ (@And.right _ _
                                                                       (@Model.rho_basic _ _ _)))
                                                                     have q50 := fun (q46 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q47 q4 true q48 q46 (@And.left _ _ (@Model.rho_basic _ _ _))
                                                                     have q51 := @Iff.mpr (Tropic.Good Mist.kit true false q12) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false q27) (byContradiction q50)
                                                                     let q52 := Tropic.Op.sup Mist.kit (Model.rho E.toModel (World.fin e) P) q47
                                                                     let q53 := Tropic.Op.mul Mist.kit q12 q52
                                                                     have q54 := Tropic.Op.maxY Mist.kit (Model.rho E.toModel (World.fin e) P) q47
                                                                     have q55 := Mist.Rule.bridge_nn q52 q47 false q54 (@And.left _ _ (@Model.rho_basic _ _ _))
                                                                     have q57 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q53)) (Tropic.Op.leSub Mist.kit q2 q53) (@And.left _ _ (@Model.rho_add_rules _ _ P _))
                                                                     have q58 := Tropic.Step.of_zero _ _ true (byContradiction q37)
                                                                     have q87 := fun (q1 : ¬q2 = 1) => have q45 := (fun (q41 : Tropic.Good Mist.kit true false q42) => have q44 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q42)
                                                                       (Tropic.Op.eqSub Mist.kit q2 q4) (Tropic.Step.sign_zero _ _ q41 q43) :); (q1 q44 :) :); have q64 := (fun (q40 : Tropic.Good Mist.kit false false q12) =>
                                                                       have q56 := (Tropic.Step.prod_sign _ _ q52 q53 (@Eq.refl ℝ q53) _ false (Tropic.Step.of_zero Mist.kit q12 true q40) q55 :);
                                                                       have q59 := (Mist.Rule.bridge_nn q8 q2 true q58 (Mist.Rule.bridge_nn q2 q53 true q57 q56) :); have q60 := (Tropic.Step.prod_sign _ _ q8 q14 rfl _ true q51 q59 :);
                                                                       have q61 := (Mist.Rule.bridge_nn q6 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q14) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q60 :); have q62 := (@Iff.mp
                                                                       (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true (sum_far _ hp hp)) q61 :); (Mist.Rule.bridge_pn q2 q4 true q45 q62
                                                                       (@And.left _ _ (@Model.rho_basic _ _ _)) :) :); have q70 := (fun (q65 : Tropic.Good Mist.kit false false q8) => have q66 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ q51
                                                                       (Tropic.Step.of_zero _ _ true q65) :); have q67 := (Mist.Rule.bridge_nn q6 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q14) (@And.left _ _
                                                                       (@Model.rho_add_rules _ _ _ _))) q66 :); have q68 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true
                                                                       (sum_far _ hp hp)) q67 :); (Mist.Rule.bridge_pn q2 q4 true q45 q68 (@And.left _ _ (@Model.rho_basic _ _ _)) :) :); have q71 := (Tropic.Step.prod_nz Mist.kit q12 q8 q14
                                                                       (@Eq.refl ℝ q14) q64 q70 :); have q72 := (Tropic.Step.of_zero Mist.kit q16 false (Mist.Rule.log_mul _ _ _ rfl q71) :); have q73 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _
                                                                       (Tropic.spot_intro Mist.kit q17 8 q16 25 rfl rfl) q72 :); have q76 := (fun (q74 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q2 q4 true q45 (@Iff.mp _ _
                                                                       (Mist.Rule.eq_sign _ q4 true (sum_far _ hp hp)) q74) (@And.left _ _ (@Model.rho_basic _ _ _)) :); have q77 := (Mist.Rule.bridge_lr q6 q14 false (@Iff.mp _ _
                                                                       (@Tropic.Op.leSub _ q6 q14) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q73
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q29 q77) :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 25 4))) q39 _ q78 :); have q85 := (fun (q80 : Tropic.Good Mist.kit true true q2) =>
                                                                       have q81 := (Tropic.Step.prod_sign _ _ q8 q14 rfl _ true q51 (Mist.Rule.bridge_nn q8 q2 true q58 q80) :); have q82 := (Mist.Rule.bridge_nn q6 q14 true (@Iff.mp _ _
                                                                       (@Tropic.Op.leSub _ q6 q14) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q81 :); have q83 := (@Iff.mp (Tropic.Good Mist.kit true true q6)
                                                                       (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true (sum_far _ hp hp)) q82 :); (Mist.Rule.bridge_pn q2 q4 true q45 q83 (@And.left _ _
                                                                       (@Model.rho_basic _ _ _)) :) :); (Tropic.Lin.finish Mist.kit q17 true q5 false (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl)
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6))
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q79) 0 (@Tropic.checked _ q17 _ 25 rfl rfl)
                                                                                                           (Mist.Rule.bridge_sr q2 q4 false q45 q85) :)
                                                                     exact byContradiction q87)

lemma ne (hp : P ∈ L.disk) : P+L.a ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := P + L.a
                                              have q5 := And.right (Model.rho_basic E.toModel (World.fin e) q2)
                                              have q7 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true (rho _ hp)
                                              have q9 := fun (q1 : ¬q2 ≠ 0) => have q4 := (fun (q3 : ¬q2 = 0) => q1 (Iff.mpr (Iff.refl (¬q2 = 0)) q3) :); have q6 := (Tropic.Step.of_zero Mist.kit (Model.rho E.toModel (World.fin e) q2) true
                                                (Iff.mpr (And.right q5) (byContradiction q4)) :); have q8 := (@Iff.mp (Tropic.Good Mist.kit true true (Model.rho E.toModel (World.fin e) q2)) (Tropic.Good Mist.kit true true
                                                (Tropic.Step.one Mist.kit)) q7 q6 :); (Tropic.Step.pos_one _ q8 :)
                                              exact byContradiction q9)

def coord := shift L.a (x E)

lemma eval (P) : L.coord.eval P = E.T.x (P+L.a) := by simp [coord]

lemma isometry (hp : P ∈ L.disk) (hq : Q ∈ L.disk) :
    (World.fin e).v (L.coord.eval P - L.coord.eval Q) = E.rho (World.fin e) (P-Q) := by
  rw [eval,eval]
  simpa [E.delta_good e L.good,L.rho hp,L.rho hq,L.sum_far hp hq] using
    E.chordal (World.fin e) (L.ne hp) (L.ne hq)

lemma clean : L.disk.Clean K L.coord := by
  refine ⟨(based_x K).shift L.defined, ?_, ?_⟩
  · exact fun hp => (reg_shift ..).mpr (reg_x (L.ne hp))
  intro P hp
  rw [eval, ← eval_x]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v (World.fin e)) (FF.eval (x E) (P + L.a))
   let q3 := Real.log q2
   let q4 := Tropic.Step.one Mist.kit
   let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
   let q6 := Model.rho E.toModel (World.fin e) (P + L.a)
   let q7 := Tropic.Op.pow Mist.kit q6 2
   let q8 := Real.log q7
   let q9 := Tropic.Op.mul Mist.kit q2 q7
   let q10 := Real.log q9
   let q11 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 q8) q10
   let q12 := Geo.slack E (World.fin e)
   let q13 := Real.log (Tropic.Op.pow Mist.kit q12 3)
   let q14 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) (Tropic.fork Mist.kit 3 (fun h =>
                                            q8) fun h => Real.log q6))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit q3 q8) (Tropic.fork Mist.kit 6 (fun h => q11) fun h => q10)) (Tropic.fork Mist.kit 8
     (fun h => q13) (Tropic.fork Mist.kit 9 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit q10 q13))) }
   have q15 := Tropic.spot_intro Mist.kit q14 1 (Real.log q4) 33 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q5 33 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro Mist.kit q14 2 q3 33 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
   have q17 := Tropic.spot_intro Mist.kit q14 4 (Real.log q6) 33 rfl rfl
   have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q14 3 q8 33 rfl rfl) _ _ q17 _ _ (Mist.Rule.log_pow q6 2)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q18
   have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q14 q3 _ (Tropic.spot_intro Mist.kit q14 2 q3 33 rfl rfl) q8 _ (Tropic.spot_intro Mist.kit q14 3 q8 33 rfl rfl) _ _ (@Tropic.spot_intro _ q14 5 _ 33 rfl rfl) rfl)
   have q21 := Tropic.spot_intro Mist.kit q14 5 (Tropic.Op.add Mist.kit q3 q8) 33 rfl rfl
   have q22 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q3 q8) q10
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 6 q11 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 7 q10 33 rfl rfl) _ _ q21 q22
   have q24 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
   have q25 := Tropic.spot_intro Mist.kit q14 9 (Real.log q12) 33 rfl rfl
   have q26 := Tropic.Lin.rscale Mist.kit q14 q13 (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.spot_intro Mist.kit q14 8 q13 33 rfl rfl) (Real.log q12) (Tropic.Pack.spot (Nat.pow 33 9)) q25 1 3 (Mist.Rule.log_pow q12 3)
   have q27 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 9)) 3))) q26
   have q28 := Tropic.spot_intro Mist.kit q14 10 (Tropic.Op.sub Mist.kit q10 q13) 33 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ q28 _ _ (Tropic.spot_intro Mist.kit q14 8 q13 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 7 q10 33 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q13)
   have q30 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ q14 _ _ q17 _ _ q15 (@Mist.Rule.eq_log q6 q4 (@rho E K p e P L hp))) 2
   have q31 := Mist.Rule.eq_log _ q4 (Geo.slack_good _ e (@good p E K e L))
   have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q25 _ _ q15 q31)
   have q33 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzTimes _ _ _ q32 3)
   have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29) _ q33
   have q35 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q34)
   let q40 := Model.rho E.toModel (World.fin e) L.a
   have q41 := @Iff.mp (q40 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q40 q4)) (Tropic.Op.leSub Mist.kit q40 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
   have q43 := fun (q39 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q40 q4 true q41 q39 (@And.left _ _ (@Model.rho_basic _ _ _))
   have q49 := fun (q46 : Tropic.Good Mist.kit false false q7) => have q47 := (Tropic.Step.of_zero Mist.kit q6 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q6 q7 1 rfl) q46) :); have q48 := (@Iff.mp (Tropic.Good Mist.kit true true q6)
     (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true (rho _ hp)) q47 :); (Tropic.Step.pos_one _ q48 :)
   have q54 := Tropic.Step.prod_sign Mist.kit q2 q7 q9 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.pow_even Mist.kit q6 q7 1 rfl)
   have q61 := fun (q1 : ¬q2 ≤ 1) => have q38 := (fun (q37 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q4) q37) :); have q45 := (fun
     (q36 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q4 false q38 (byContradiction q43) (Tropic.Step.of_zero Mist.kit q2 true q36) :); have q50 := (Tropic.Step.prod_nz Mist.kit q2 q7 q9 (@Eq.refl ℝ q9) q45 q49 :);
     have q51 := (Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q50) :); have q52 := (Tropic.Lin.ofGood Mist.kit q14 true q5 true q11 (Tropic.Pack.spot (Nat.pow 33 6))
     (Tropic.spot_intro Mist.kit q14 6 q11 33 rfl rfl) q51 :); have q56 := (fun (q53 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q2 q7 q9 (@Eq.refl ℝ q9) q45 q49 (Tropic.Step.sign_zero _ _ q54 q53) :);
     have q57 := (Mist.Rule.bridge_lr q9 (Tropic.Op.pow Mist.kit q12 3) false (@Iff.mp _ _ (@Tropic.Op.leSub _ q9 _) (@x_upper E _ _)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) q52
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q28 q57) :); have q59 := (Mist.Rule.bridge_s q2 q4 false q38 (Tropic.Step.pos_one Mist.kit) :);
     (Tropic.Lin.finish Mist.kit q14 true q5 true (Tropic.Pack.spot (Nat.pow 33 0)) (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 3)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 9)) 3)))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))) 3)))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q58) 0 (@Tropic.checked _ q14 _ 33 rfl rfl) q59 :)
   exact byContradiction q61)

def chart (hp : P ∈ L.disk) : Chart E P := by
  refine ⟨L.coord - constant (L.coord.eval P), ?_⟩
  rw [eval, coord, ← FF.algebraMap_eq, ← (shift L.a).commutes, ← map_sub, jump_shift]
  exact jump_dx E (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := P + L.a + (P + L.a)
                       have q5 := And.right (Model.rho_basic E.toModel (World.fin e) q2)
                       let q6 := Model.rho E.toModel (World.fin e) q2
                       have q8 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true (sum_far _ hp hp)
                       have q10 := fun (q1 : ¬q2 ≠ 0) => have q4 := (fun (q3 : ¬q2 = 0) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q7 := (Tropic.Step.of_zero Mist.kit q6 true (Iff.mpr (And.right q5) (byContradiction q4)) :);
                         have q9 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q8 q7 :); (Tropic.Step.pos_one _ q9 :)
                       exact byContradiction q10))

lemma reg (hp : P ∈ L.disk) (hq : Q ∈ L.disk) : (L.chart hp).t.Reg Q :=
  (L.clean.reg hq).sub (reg_constant ..)

lemma dist (hp : P ∈ L.disk) (hq : Q ∈ L.disk) :
    (World.fin e).v ((L.chart hp).t.eval Q) = E.rho (.fin e) (Q-P) := by
  simp only [chart, eval_sub (L.clean.reg hq) (reg_constant ..), eval_constant]
  exact L.isometry hq hp

lemma based (hp : P ∈ L.disk) (hP : P ∈ Defined E K) : (L.chart hp).Based K :=
  ⟨hP,L.clean.based.sub (based_constant (L.clean.based.eval hP))⟩

lemma tail (hp : P ∈ L.disk) (hf : L.disk.Holds f 1) :
    L.disk.Holds ((L.chart hp).tail f) 1 := by
  rw [Chart.tail, show (1:ℝ) = (World.fin e).loss 2 * 1 / 1 by simp]
  apply (hf.sub (Disk.holds_constant (hf.le hp))).over _ one_pos
  · intro b hb
    filter_upwards [L.disk.near, L.disk.far hb, L.disk.far (L.near hp)] with Q hq h h'
    rw [L.dist hp hq]
    change b < E.rho (.fin e) (Q-L.center) at h
    change _ < E.rho (.fin e) (Q-L.center) at h'
    rw [show Q-L.center = Q-P+(P-L.center) by abel] at h h'
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Model.rho E.toModel (World.fin e) (Q - P)
     let q3 := Tropic.Op.sub Mist.kit (Real.log b) (Real.log q2)
     let q4 := Model.rho E.toModel (World.fin e) (Q - P + (P - L.center))
     let q5 := Model.rho E.toModel (World.fin e) (P - L.center)
     let q6 := Tropic.Op.sup Mist.kit q2 q5
     let q7 := Real.log q6
     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q9 := World.loss (World.fin e) 2
     let q10 := Tropic.Op.mul Mist.kit q9 q6
     let q11 := Tropic.Step.one Mist.kit
     let q12 := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)
     let q13 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q3) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log b)
                                              fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log b))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q7 (Real.log q2))
                                              (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q9) q7) fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q7) (Real.log q10)) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q10))) (Tropic.fork Mist.kit 13
       (Tropic.fork Mist.kit 12 (fun h => Real.log q11) fun h => q12) (Tropic.fork Mist.kit 14 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit q7 (Real.log q5)))) }
     have q14 := Tropic.spot_intro Mist.kit q13 3 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log b)) 27 rfl rfl
     have q15 := Tropic.spot_intro Mist.kit q13 2 (Real.log b) 27 rfl rfl
     have q16 := Tropic.spot_intro Mist.kit q13 4 (Real.log q4) 27 rfl rfl
     have q17 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log b)
     have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
     have q19 := Tropic.spot_intro Mist.kit q13 5 (Tropic.Op.sub Mist.kit q7 (Real.log q2)) 27 rfl rfl
     have q20 := Tropic.spot_intro Mist.kit q13 1 (Real.log q2) 27 rfl rfl
     have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ (Tropic.spot_intro Mist.kit q13 6 q7 27 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q2))
     have q22 := Tropic.Op.subRow Mist.kit (Real.log b) (Real.log q2)
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 0 q3 27 rfl rfl) _ _ q20 _ _ q15 q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 7 _ 27 rfl rfl) q7 _ (Tropic.spot_intro Mist.kit q13 6 q7 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 8 _ 27 rfl rfl) rfl) _
       (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 8 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q26 := Tropic.spot_intro Mist.kit q13 7 (Real.log q9) 27 rfl rfl
     have q27 := Tropic.spot_intro Mist.kit q13 12 (Real.log q11) 27 rfl rfl
     have q28 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) 2
     have q29 := Tropic.Lin.req _ _ _ _ q26 _ _ q27 (Mist.Rule.eq_log _ q11 q28)
     have q30 := Tropic.spot_intro Mist.kit q13 11 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q10)) 27 rfl rfl
     have q31 := Tropic.spot_intro Mist.kit q13 10 (Real.log q10) 27 rfl rfl
     have q32 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q10)
     have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q16 q32) _ (Tropic.Lin.rzNeg _ _ _ q29)
     have q34 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q33)
     have q37 := fun (q35 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q4 b)) => have q36 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 b)) (Tropic.Op.leSub Mist.kit q4 b)
       (@Tropic.Step.sign_cover _ _ q35) :); (Iff.mp (Tropic.Op.ltNot Mist.kit b q4) h q36 :)
     have q43 := Tropic.Step.of_zero Mist.kit (Real.log q11) true Real.log_one
     have q47 := Tropic.spot_intro Mist.kit q13 14 (Real.log q5) 27 rfl rfl
     have q48 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q5)
     have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 13 q12 27 rfl rfl) _ _ q47 _ _ q16 q48
     have q50 := Tropic.spot_intro Mist.kit q13 15 (Tropic.Op.sub Mist.kit q7 (Real.log q5)) 27 rfl rfl
     have q51 := Tropic.Lin.radd _ _ _ _ q50 _ _ q47 _ _ (Tropic.spot_intro Mist.kit q13 6 q7 27 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q5))
     have q52 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro Mist.kit q13 6 q7 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 8 _ 27 rfl rfl) rfl
     have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
     have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 9 _ 27 rfl rfl) _ _ q31 _ _ (@Tropic.spot_intro _ q13 8 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q33
     have q55 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54)
     have q56 := Tropic.Lin.plus _ _ _ _ _ q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q27 q43)
     have q62 := fun (q60 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q5)) => have q61 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q5)) (Tropic.Op.leSub Mist.kit q4 q5) q60 :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q5 q4) h' q61 :)
     have q63 := @Iff.mp (q4 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q11)) (Tropic.Op.leSub Mist.kit q4 q11) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
     have q66 := fun (q59 : Tropic.Good Mist.kit false false q9) => have q64 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q11) (Mist.Rule.eq_sign _ q11 true q28)
       (Tropic.Step.of_zero Mist.kit q9 true q59) :); (Mist.Rule.bridge_pn q4 q5 false q62 (@And.left _ _ (@Model.rho_basic _ _ _)) (Mist.Rule.bridge_nn q4 q11 true q63 q64) :)
     let q69 := Model.rho E.toModel (World.fin e) L.center
     have q70 := @Iff.mp (q69 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q69 q11)) (Tropic.Op.leSub Mist.kit q69 q11) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
     have q72 := fun (q68 : ¬Tropic.Good Mist.kit true false q11) => Mist.Rule.bridge_np q69 q11 true q70 q68 (@And.left _ _ (@Model.rho_basic _ _ _))
     have q73 := @Iff.mpr (Tropic.Good Mist.kit true false q9) (Tropic.Good Mist.kit true false q11) (Mist.Rule.eq_sign _ q11 false q28) (byContradiction q72)
     have q77 := fun (q67 : Tropic.Good Mist.kit false false q6) => have q74 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ q73 (Tropic.Step.of_zero _ _ true q67) :); have q75 := (Mist.Rule.bridge_nn q4 q10 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q4 q10) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q74 :); (Mist.Rule.bridge_pn q4 q5 false q62 (@And.left _ _ (@Model.rho_basic _ _ _)) q75 :)
     have q78 := Tropic.Step.prod_nz Mist.kit q9 q6 q10 (@Eq.refl ℝ q10) q66 q77
     have q79 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q7) (Real.log q10)) false (Mist.Rule.log_mul _ _ _ rfl q78)
     have q80 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro _ q13 9 _ 27 rfl rfl) q79
     have q81 := Mist.Rule.bridge_pn q4 q5 false q62 (@And.left _ _ (@Model.rho_basic _ _ _))
     have q82 := Mist.Rule.bridge_lr q4 q10 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q10) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q81
     have q83 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q12 true _ _ q30 q82)
     have q92 := fun (q46 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q6 q2)) => have q57 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q2 q5 q46) :); have q58 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit q7 (Real.log q5)) true q57 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q50 q58) _ q83 :);
       have q86 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q2 q5 q46) :); have q90 := (fun (q85 : Tropic.Good Mist.kit true true q5) => have q87 := (Tropic.Step.prod_sign _ _ q6 q10 rfl _ true q73
       (Mist.Rule.bridge_nn q6 q5 true q86 q85) :); have q88 := (Mist.Rule.bridge_nn q4 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q10) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q87 :); (Mist.Rule.bridge_pn q4 q5 false q62
       (@And.left _ _ (@Model.rho_basic _ _ _)) q88 :) :); (Tropic.Lin.finish Mist.kit q13 true q12 true (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro Mist.kit q13 13 q12 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 14)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot
                                                              (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                                              (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q84) 0
                                                              (@Tropic.checked _ q13 _ 27 rfl rfl) (Mist.Rule.bridge_s q4 q5 false q62 q90) :)
     have q93 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q7 (Real.log q2)) true (Mist.Rule.bridge_eq _ _ (byContradiction q92))
     have q94 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro _ q13 9 _ 27 rfl rfl) q79
     have q95 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q3 true _ _ q30 q82)
     have q96 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q19 q93) _ q95
     have q98 := Tropic.Step.of_zero _ _ true (byContradiction q92)
     have q102 := fun (q97 : Tropic.Good Mist.kit true true q2) => have q99 := (Tropic.Step.prod_sign _ _ q6 q10 rfl _ true q73 (Mist.Rule.bridge_nn q6 q2 true q98 q97) :); have q100 := (Mist.Rule.bridge_nn q4 q10 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q4 q10) (@And.left _ _ (@Model.rho_add_rules _ _ _ _))) q99 :); (Mist.Rule.bridge_pn q4 q5 false q62 (@And.left _ _ (@Model.rho_basic _ _ _)) q100 :)
     have q104 := fun (q1 : ¬b ≤ q2) => have q40 := (fun (q38 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit b q2)) => have q39 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit b q2))
       (Tropic.Op.leSub Mist.kit b q2) q38 :); (q1 q39 :) :); have q41 := (Mist.Rule.bridge_pn b q2 false q40 (@And.left _ _ (@Model.rho_basic _ _ _)) :); have q42 := (Mist.Rule.bridge_l q4 b false (byContradiction q37) q41 :);
       have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Lin.ofGood _ _ true q3 false _ _ q14 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q27 q43) :);
       have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q34) _ q44 :); (Tropic.Lin.finish Mist.kit q13 true q3 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                                                                                 (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                 (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))
                                                                                                 (Tropic.Lin.plus _ _ _ _ _ q45 _ q96) 0 (@Tropic.checked _ q13 _ 27 rfl rfl) (Mist.Rule.bridge_s b q2 false q40 q102) :)
     exact byContradiction q104)
  · intro Q hq
    rcases eq_or_ne Q P with rfl|hne
    · exact (L.chart hp).tail_reg (hf.reg hp)
    · apply ((hf.reg hq).sub (reg_constant ..)).over
      rw [jump_zero_iff, ← (World.fin e).v.pos_iff, L.dist hp hq]
      exact E.rho_pos _ (sub_ne_zero.mpr hne)

lemma lipschitz (hp : P ∈ L.disk) (hq : Q ∈ L.disk) (hf : L.disk.Holds f 1) :
    (World.fin e).v (f.eval Q - f.eval P) ≤ E.rho (.fin e) (Q-P) := by
  have h := L.tail hp hf
  rw [← eval_constant (E := E) Q (f.eval P),
    ← eval_sub (hf.reg hq) (reg_constant ..), ← (L.chart hp).tail_eq,
    eval_mul (h.reg hq) (L.reg hp hq), map_mul, L.dist hp hq]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v (World.fin e)) (FF.eval (Chart.tail (chart L hp) f) Q)
   let q3 := Model.rho E.toModel (World.fin e) (Q - P)
   let q4 := Real.log q2
   let q5 := Real.log q3
   let q6 := Tropic.Op.add Mist.kit q4 q5
   let q7 := Tropic.Op.mul Mist.kit q2 q3
   let q8 := Real.log q7
   let q9 := Tropic.Op.sub Mist.kit q6 q8
   let q10 := Tropic.Op.sub Mist.kit q8 q5
   let q11 := Tropic.Step.one Mist.kit
   let q12 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => q5) (Tropic.fork Mist.kit 2 (fun h => q6) fun h => q9)) (Tropic.fork Mist.kit 5
     (Tropic.fork Mist.kit 4 (fun h => q8) fun h => q10) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit q4 (Real.log q11)) fun h => Real.log q11)) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 0 q4 17 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 2 q6 17 rfl rfl) (@Eq.refl ℝ q6)
   have q14 := Tropic.Lin.radd Mist.kit q12 q9 (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro Mist.kit q12 3 q9 17 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro Mist.kit q12 4 q8 17 rfl rfl) q6 (Tropic.Pack.spot
     (Nat.pow 17 2)) (Tropic.spot_intro Mist.kit q12 2 q6 17 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
   have q15 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) q14
   have q16 := Tropic.Lin.radd Mist.kit q12 q10 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro Mist.kit q12 5 q10 17 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro Mist.kit q12 1 q5 17 rfl rfl) q8 (Tropic.Pack.spot
     (Nat.pow 17 4)) (Tropic.spot_intro Mist.kit q12 4 q8 17 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q5)
   have q17 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) q16
   have q18 := Tropic.spot_intro Mist.kit q12 7 (Real.log q11) 17 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit q12 6 (Tropic.Op.sub Mist.kit q4 (Real.log q11)) 17 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ q18 _ _ (Tropic.spot_intro Mist.kit q12 0 q4 17 rfl rfl) (Tropic.Op.subRow Mist.kit q4 (Real.log q11))
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q15) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
   have q25 := And.left (Model.rho_basic E.toModel (World.fin e) (Q - P))
   have q36 := Tropic.Step.of_zero Mist.kit (Real.log q11) true Real.log_one
   have q40 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q11)) (Tropic.Op.leSub Mist.kit q2 q11) (Disk.Holds.le h hq)
   have q47 := fun (q1 : ¬q2 * q3 ≤ q3) => have q24 := (fun (q23 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q7 q3) q23) :); have q28 := (fun
     (q22 : Tropic.Good Mist.kit false false q2) => have q26 := (Tropic.Step.prod_sign Mist.kit q2 q3 q7 (@Eq.refl ℝ q7) true false (Tropic.Step.of_zero Mist.kit q2 true q22) q25 :); (Mist.Rule.bridge_pn q7 q3 false q24 (@And.left _ _
     (@Model.rho_basic _ _ _)) q26 :) :); have q31 := (fun (q29 : Tropic.Good Mist.kit false false q3) => have q30 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     (Tropic.Step.of_zero Mist.kit q3 true q29) :); (Mist.Rule.bridge_pn q7 q3 false q24 q25 q30 :) :); have q32 := (Tropic.Step.prod_nz Mist.kit q2 q3 q7 rfl q28 q31 :); have q33 := (Tropic.Step.of_zero Mist.kit q9 false
     (Mist.Rule.log_mul _ _ _ rfl q32) :); have q34 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q12 3 q9 17 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q21)
     (Tropic.Pack.spot (Nat.pow 17 3)) q34 :); have q39 := (fun (q37 : Tropic.Good Mist.kit true true q2) => have q38 := (Tropic.Step.prod_sign Mist.kit q2 q3 q7 (@Eq.refl ℝ q7) true false q37 q25 :);
     (Mist.Rule.bridge_pn q7 q3 false q24 q25 q38 :) :); have q41 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q19 (Mist.Rule.bridge_lr q2 q11 false q40 q39) :); have q42 := (Tropic.Lin.plus Mist.kit q12 true q10 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q41 :); have q45 := (fun (q43 : Tropic.Good Mist.kit true true q3) =>
     have q44 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q43 :); (Mist.Rule.bridge_pn q7 q3 false q24 q25 q44 :) :);
     (Tropic.Lin.finish Mist.kit q12 true q10 true (Tropic.Pack.spot (Nat.pow 17 5)) (@Tropic.spot_intro _ _ 5 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
        (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))))) (Tropic.Pack.spot (Nat.pow 17 3)))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q42) 0 (@Tropic.checked _ q12 _ 17 rfl rfl)
        (Mist.Rule.bridge_s q7 q3 false q24 q45) :)
   exact byContradiction q47)

lemma unit {f : L.disk.algebra K} (h : (World.fin e).v (f.val.eval L.center) = 1) :
    IsUnit f := by
  have hf : L.disk.Clean K f.val := f.property
  have he (Q) (hq : Q ∈ L.disk) : (World.fin e).v (f.val.eval Q) = 1 := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.v (World.fin e)
     let q3 := DFunLike.coe q2 (FF.eval f.val Q)
     let q4 := FF.eval f.val L.center
     let q5 := DFunLike.coe q2 q4
     let q6 := Tropic.Step.one Mist.kit
     let q7 := Model.rho E.toModel (World.fin e) (Q - L.center)
     let q8 := Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)
     let q9 := DFunLike.coe q2 (FF.eval f.val Q - q4)
     let q10 := Real.log q3
     let q11 := Tropic.Op.sub Mist.kit q10 (Real.log q6)
     let q12 : (Tropic.Basis Mist.kit) := { base := 15, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => q8) (Tropic.fork Mist.kit 3
                                              (fun h => Real.log q7) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q7)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit
       (Real.log q5) (Real.log q9)) (Tropic.fork Mist.kit 7 (fun h => q11) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Tropic.Op.sub Mist.kit q10 (Real.log q5)))) }
     have q13 := Tropic.spot_intro Mist.kit q12 0 (Real.log q5) 15 rfl rfl
     have q14 := Tropic.spot_intro Mist.kit q12 1 (Real.log q6) 15 rfl rfl
     have q15 := Tropic.Lin.req _ _ _ _ q13 _ _ q14 (Mist.Rule.eq_log _ q6 h)
     have q16 := Tropic.spot_intro Mist.kit q12 3 (Real.log q7) 15 rfl rfl
     have q17 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q7)
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 2 q8 15 rfl rfl) _ _ q16 _ _ q14 q17
     have q19 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q18)
     have q20 := Tropic.spot_intro Mist.kit q12 4 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q7)) 15 rfl rfl
     have q21 := Tropic.spot_intro Mist.kit q12 5 (Real.log q9) 15 rfl rfl
     have q22 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q7)
     have q23 := Tropic.spot_intro Mist.kit q12 6 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9)) 15 rfl rfl
     have q24 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q9)
     have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q16 _ _ q21 q22) _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q21 _ _ q13 q24)
     have q26 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q25)
     have q30 := fun (q28 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7)) => @Iff.mp (q7 < 1) _ (Tropic.Op.ltNot Mist.kit q7 q6) (near _ hq) (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q7) q28)
     have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 7 q11 15 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro Mist.kit q12 8 q10 15 rfl rfl) (Tropic.Op.subRow Mist.kit q10 (Real.log q6))
     have q33 := Tropic.spot_intro Mist.kit q12 9 (Tropic.Op.sub Mist.kit q10 (Real.log q5)) 15 rfl rfl
     have q34 := Tropic.Lin.radd _ _ _ _ q33 _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 8 q10 15 rfl rfl) (Tropic.Op.subRow Mist.kit q10 (Real.log q5))
     have q35 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q34)
     have q36 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q35)
     have q37 := @Mist.Ultra.sub _ _ _ (FF.eval f.val Q) q4 (@World.instUltraComplexVFin p e)
     let q43 := Tropic.Op.sub Mist.kit q3 q6
     have q45 := Mist.Rule.bridge_pn q6 q7 false q30 (@And.left _ _ (@Model.rho_basic _ _ _))
     have q47 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus _ q12 _ (@Tropic.Lin.rzNeg _ q12 _ q32) _ (@Tropic.Lin.rzPlus _ q12 _ (@Tropic.Lin.rzNeg _ q12 _ q15) _ q34))
     have q59 := fun (q57 : Tropic.Good Mist.kit true true q5) => Mist.Rule.bridge_pn q6 q7 false q30 (@And.left _ _ (@Model.rho_basic _ _ _)) (@Iff.mp _ _ (Mist.Rule.eq_sign _ q6 true h) q57)
     have q67 := lipschitz _ (@mem E K p e L) hq (Disk.Clean.holds hf)
     have q68 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q7)) (Tropic.Op.leSub Mist.kit q9 q7) q67
     have q76 := fun (q1 : ¬q3 = 1) => have q62 := (fun (q31 : ¬DFunLike.coe q2 q4 ≤ DFunLike.coe q2 (FF.eval f.val Q - q4)) => have q38 := (Tropic.Op.orElim _ _ (And.left (And.right q37)) q31 :); have q39 := (@Iff.mp _
       (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q5)) (Tropic.Op.eqSub Mist.kit q3 q5) q38 :); have q40 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q10 (Real.log q5)) false (Mist.Rule.bridge_eq _ _ q39) :);
       have q41 := (Tropic.Lin.plus _ _ _ _ _ q36 (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q33 q40) :); have q48 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q10 (Real.log q5)) true
       (Mist.Rule.bridge_eq _ _ q39) :); have q49 := (Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q33 q48) :); have q51 := (fun
       (q46 : ¬Tropic.Good Mist.kit true true q11) => Tropic.Lin.finish Mist.kit q12 true q11 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro Mist.kit q12 7 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) q49 0 (@Tropic.checked _ q12 _ 15 rfl rfl) q46 :); have q53 := (fun (q44 : ¬Tropic.Good Mist.kit true true q43) => Mist.Rule.bridge_s q3 q6 false q44 q45 (byContradiction q51) :);
       have q56 := (fun (q42 : Tropic.Good Mist.kit true false q43) => have q54 := (Tropic.Step.sign_zero _ _ q42 (byContradiction q53) :); have q55 := (@Iff.mpr (q3 = 1) (Tropic.Good Mist.kit false false q43)
       (Tropic.Op.eqSub Mist.kit q3 q6) q54 :); (q1 q55 :) :); have q60 := (Mist.Rule.bridge_np q3 q5 false (Tropic.Step.of_zero _ _ false q39) q59 :); (Tropic.Lin.finish Mist.kit q12 true q11 false (Tropic.Pack.spot (Nat.pow 15 7))
       (Tropic.spot_intro Mist.kit q12 7 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9))
       (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))))) (Tropic.Pack.spot (Nat.pow 15 9))) q41 0 (@Tropic.checked _ q12 _ 15 rfl rfl) (Mist.Rule.bridge_sr q3 q6 false q56 q60) :) :);
       have q63 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q9)) (Tropic.Op.leSub Mist.kit q5 q9) (byContradiction q62) :); have q66 := (fun (q27 : Tropic.Good Mist.kit true true q9) => have q64 := (@Iff.mp
       (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ q6 true h) (Mist.Rule.bridge_nn q5 q9 true q63 q27) :); (Mist.Rule.bridge_pn q6 q7 false q30 (@And.left _ _
       (@Model.rho_basic _ _ _)) q64 :) :); have q69 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q20 (Mist.Rule.bridge_lr q9 q7 false q68 q66) :); have q70 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q23
       (Mist.Rule.bridge_lr q5 q9 false q63 q59) :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q70 :); have q74 := (fun
       (q72 : Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_pn q6 q7 false q30 (@And.left _ _ (@Model.rho_basic _ _ _)) (@Iff.mp _ _ (Mist.Rule.eq_sign _ q6 true h) (@Mist.Rule.bridge_nn q5 q9 _ q63
       (@Mist.Rule.bridge_nn q9 q7 _ q68 q72))) :); (Tropic.Lin.finish Mist.kit q12 true q8 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro _ _ 2 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                                       (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q71) 0 (@Tropic.checked _ q12 _ 15 rfl rfl) (Mist.Rule.bridge_s q6 q7 false q30 q74) :)
     exact byContradiction q76)
  have hj (Q) (hq : Q ∈ L.disk) : f.val.Jump Q 0 :=
    jump_zero_iff.mpr ((World.fin e).v.pos_iff.mp (by rw [he Q hq]; exact one_pos))
  have hg : L.disk.Clean K f.val⁻¹ :=
    ⟨hf.based.inv, fun hq => (hj _ hq).inv.reg, fun hq => by simp [he _ hq]⟩
  exact IsUnit.of_mul_eq_one ⟨_,hg⟩ (Subtype.ext (mul_inv_cancel₀ (hj _ L.mem).ne))

lemma clean_tail (hp : P ∈ L.disk) (hP : P ∈ Defined E K) (hf : L.disk.Clean K f) :
    L.disk.Clean K ((L.chart hp).tail f) :=
  ⟨(hf.based.sub (based_constant (hf.based.eval hP))).div (L.based hp hP).t, L.tail hp hf.holds⟩

lemma newton (s : Multiset Pt)
    (hs : ∀ P ∈ s, P ∈ L.disk ∧ P ∈ Defined E K)
    (hf : L.disk.Clean K f) :
    ∃ g ∈ polys (slice K e), ∀ Q ∈ L.disk, (f - aeval L.coord g).Van Q (s.count Q) := by
  induction s using Multiset.induction generalizing f with
  | empty =>
    exact ⟨0,zero_mem _,fun Q hq => by simpa using hf.reg hq⟩
  | cons P s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
    obtain ⟨⟨hp,hP⟩,hs⟩ := hs
    obtain ⟨g,hg,h⟩ := ih hs (L.clean_tail hp hP hf)
    refine ⟨C (f.eval P) + g * (X-C (L.coord.eval P)),
      add_mem (polys.c (hf.eval hp hP)) (mul_mem hg (sub_mem polys.x
        (polys.c (L.clean.eval hp hP)))), ?_⟩
    intro Q hq
    rw [map_add, map_mul, map_sub, aeval_X, aeval_C, aeval_C, ← sub_sub,
      FF.algebraMap_eq, ← (L.chart hp).tail_eq]
    change (_ - _ * (L.chart hp).t).Van _ _
    rw [← sub_mul, Multiset.count_cons]
    split
    · subst Q
      simpa using (h P hp).mul (L.chart hp).van
    · simpa using (h Q hq).mul_left (L.reg hp hq)

variable {I : Type*} [Finite I] {z : I → Pt}

lemma through (hz : ∀ i, z i ∈ L.disk) (hd : ∀ i, z i ∈ Defined E K)
    (hf : L.disk.Clean K f) (k : ℕ) :
    ∃ g ∈ polys (slice K e), ∀ i, (f - aeval L.coord g).Van (z i) k := by
  let s := (Set.finite_range z).toFinset
  have mem (P) : P ∈ s.val ↔ P ∈ Set.range z := by simp [s]
  obtain ⟨g,hg,h⟩ := L.newton (k • s.val) (by
    intro P hp
    obtain ⟨i,rfl⟩ := (mem P).mp (Multiset.mem_nsmul.mp hp).2
    exact ⟨hz i,hd i⟩) hf
  refine ⟨g,hg,fun i => (h _ (hz i)).mono ?_⟩
  rw [Multiset.count_nsmul, Int.ofNat_le]
  exact Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr ((mem _).mpr ⟨i,rfl⟩))

lemma through_eval (hz : ∀ i, z i ∈ L.disk) (hd : ∀ i, z i ∈ Defined E K)
    (hf : L.disk.Clean K f) :
    ∃ g ∈ polys (slice K e), ∀ i, f.eval (z i) = g.eval (L.coord.eval (z i)) := by
  obtain ⟨g,hg,h⟩ := L.through hz hd hf 1
  refine ⟨g,hg,fun i => ?_⟩
  have hc := L.clean.reg (hz i)
  simpa only [eval_poly hc] using (eval_eq_iff (hf.reg (hz i)) (hc.poly g)).mpr (h i)

lemma through_read (hz : ∀ i, z i ∈ L.disk) (hd : ∀ i, z i ∈ Defined E K)
    (hf : L.disk.Clean K f) (k : ℕ) :
    ∃ g ∈ polys (slice K e), ∀ i (A : Read E (z i) (Jet k ℂ)),
      A.get f = aeval (A.get L.coord) g := by
  obtain ⟨g,hg,h⟩ := L.through hz hd hf k
  refine ⟨g,hg,fun i A => ?_⟩
  have hc := L.clean.reg (hz i)
  rw [← A.poly hc, ← sub_eq_zero, ← A.sub (hf.reg (hz i)) (hc.poly _)]
  exact A.vanish (h i)

end Dial

end OAI.NumberTheory.ShaFiniteness.Jets
