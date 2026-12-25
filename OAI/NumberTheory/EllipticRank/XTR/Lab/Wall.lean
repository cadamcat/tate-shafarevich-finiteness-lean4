-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Metric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

namespace Cut
variable (a b c d : E.Cut)

@[simp] theorem dim_top : (⊤ : E.Cut).dim = 1 := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.dim (kx := κ) (C := C) (X := E.V w) ⊤ = Obj.dim (E.V w) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        exact Stat.same (@stat_dim G κ C E ⊤) (@stat_one G κ C E) (id q0))); simp
@[simp] theorem dim_bot : (⊥ : E.Cut).dim = 0 := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.dim (kx := κ) (C := C) (X := E.V w) ⊥ = OfNat.ofNat (nat_lit 0) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        exact Stat.same (@stat_dim G κ C E ⊥) (@stat_zero G κ C E) (id q0))); simp

theorem dim_mono {a b : E.Cut} (h : a ≤ b) : a.dim ≤ b.dim := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.dim (a.val w) ≤ Sub.dim (b.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.le (@stat_dim G κ C E a) (@stat_dim G κ C E b) (id q0))); exact fun w => Sub.dim_mono (h w)

theorem dim_nonneg : 0 ≤ a.dim := dim_bot (E := E) ▸ dim_mono bot_le

theorem unit : a.dim ≤ 1 := (dim_mono (le_top (a := a))).trans_eq dim_top

theorem nonneg : 0 ≤ a.leak b := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), 0 ≤ Sub.leak (a.val w) (b.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.le (@stat_zero G κ C E) (@stat_leak G κ C E a b) (id q0))); intro; exact Sub.leak_nonneg ..

theorem valuation : (a ⊓ b).dim + (a ⊔ b).dim = a.dim + b.dim := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.dim (a.val w ⊓ b.val w) + Sub.dim (a.val w ⊔ b.val w) = Sub.dim (a.val w) + Sub.dim (b.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stat.add (@stat_dim G κ C E (a ⊓ b)) (@stat_dim G κ C E (a ⊔ b))
      have q2 := Stat.add (@stat_dim G κ C E a) (@stat_dim G κ C E b)
      exact Stat.same q1 q2 (id q0))); intro; exact Sub.dim_inf_add_sup ..

theorem leak_def : a.leak b = a.dim - (a ⊓ b).dim := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.leak (a.val w) (b.val w) = Sub.dim (a.val w) - Sub.dim (a.val w ⊓ b.val w) from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := Stat.sub (@stat_dim G κ C E a) (@stat_dim G κ C E (a ⊓ b))
                                                            exact Stat.same (@stat_leak G κ C E a b) q1 (id q0))); intro; rfl

theorem leak_eq : a.leak b = (a ⊔ b).dim - b.dim := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.leak (a.val w) (b.val w) = Sub.dim (a.val w ⊔ b.val w) - Sub.dim (b.val w) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q1 := Stat.sub (@stat_dim G κ C E (a ⊔ b)) (@stat_dim G κ C E b)
                                                           exact Stat.same (@stat_leak G κ C E a b) q1 (id q0))); intro; exact Sub.leak_eq ..

theorem leak_zero {a b : E.Cut} (h : a ≤ b) : a.leak b = 0 := by
  rw [leak_def,inf_eq_left.mpr h,sub_self]

theorem leak_dim : a.dim ≤ b.dim + a.leak b := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.dim (a.val w) ≤ Sub.dim (b.val w) + Sub.leak (a.val w) (b.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stat.add (@stat_dim G κ C E b) (@stat_leak G κ C E a b)
      exact Stat.le (@stat_dim G κ C E a) q1 (id q0))); intro; exact Sub.dim_le_add_leak ..

theorem triangle : a.leak c ≤ a.leak b + b.leak c := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.leak (a.val w) (c.val w) ≤ Sub.leak (a.val w) (b.val w) + Sub.leak (b.val w) (c.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stat.add (@stat_leak G κ C E a b) (@stat_leak G κ C E b c)
      exact Stat.le (@stat_leak G κ C E a c) q1 (id q0))); intro; exact Sub.leak_triangle ..

theorem leak_inf : (a ⊓ b).leak (c ⊓ d) ≤ a.leak c + b.leak d := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.leak (a.val w ⊓ b.val w) (c.val w ⊓ d.val w) ≤ Sub.leak (a.val w) (c.val w) + Sub.leak (b.val w) (d.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stat.add (@stat_leak G κ C E a c) (@stat_leak G κ C E b d)
      exact Stat.le (@stat_leak G κ C E (a ⊓ b) (c ⊓ d)) q1 (id q0))); intro; exact Sub.leak_inf_le ..

theorem leak_sup : (a ⊔ b).leak (c ⊔ d) ≤ a.leak c + b.leak d := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.leak (a.val w ⊔ b.val w) (c.val w ⊔ d.val w) ≤ Sub.leak (a.val w) (c.val w) + Sub.leak (b.val w) (d.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stat.add (@stat_leak G κ C E a c) (@stat_leak G κ C E b d)
      exact Stat.le (@stat_leak G κ C E (a ⊔ b) (c ⊔ d)) q1 (id q0))); intro; exact Sub.leak_sup_le ..

def Below (p : G.R) (a b : E.Cut) := a.leak b ≺ₐ[p] 1

variable {a b c d} {p : G.R}

theorem below (h : a ≤ b) : Below p a b := by (set_option backward.isDefEq.respectTransparency false in
                                               have q3 := @Scale.instIsStrictOrderedRingR G
                                               let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                               let q5 := Tropic.Step.one q4
                                               have q11 := fun (q1 : ¬Below p a b) => have q7 := (fun (q6 : ¬Tropic.Cmp q4 p q5 (leak a b)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q6) :); have q9 := (fun (q2 : ¬Tropic.Good q4 false false q5) =>
                                                 Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q2 (leak_zero h) :); have q10 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q9) :); (Tropic.Step.pos_one _ q10 :)
                                               exact Classical.byContradiction q11)

@[refl] theorem Below.refl (a : E.Cut) : Below p a a := below le_rfl

theorem Below.trans (h : Below p a b) (k : Below p b c) : Below p a c := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := leak a c
   let q7 := Tropic.Step.one q4
   let q8 := leak a b + leak b c
   let q9 := Tropic.Op.sub q4 q6 q8
   let q10 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak b c) (Tropic.fork q4 1 (fun h => q7) fun h => q6)) (Tropic.fork q4 3 (fun h => leak a b) (Tropic.fork q4 4 (fun h => q8) fun h =>
     q9)) }
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 3 (leak a b) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 (leak b c) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q8 11 rfl rfl) (@Eq.refl (Scale.R G) q8)
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 5 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) (Tropic.Op.subRow q4 q6 q8)
   have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
   have q17 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 (leak b c)) (Iff.refl (¬Grow p 1 (leak b c))) k
   have q19 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 (leak a b)) (Iff.refl (¬Grow p 1 (leak a b))) h
   have q22 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
   have q28 := @Iff.mp _ (Tropic.Good q4 true true q9) (Tropic.Op.leSub q4 q6 q8) (@triangle G κ C E a b c)
   have q29 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q10 5 q9 11 rfl rfl) q28
   have q39 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
   have q41 := fun (q1 : ¬Below p a c) => have q16 := (fun (q15 : ¬Tropic.Cmp q4 p q7 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16)
     (Tropic.Step.cmp_z _ _ _ _ q17) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17)
     (Tropic.Mag.rootMark q4 p) :); have q24 := (fun (q14 : Tropic.Cmp q4 q5 q6 (leak a b)) => have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3
     (leak a b) 11 rfl rfl) q14 q18 (Tropic.Mag.twoMark q4 p) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 3 (leak a b) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) q19
     (Tropic.Step.cmp_link _ _ _ _ q14 q18) _ (Tropic.Mag.plus _ _ _ _ q20 _ q21) q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 3 (leak a b) 11 rfl rfl) q24 :);
     have q26 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q25 :); have q34 := (fun (q31 : Tropic.Good q4 true true q6) => have q32 := (Tropic.Step.sign_zero q4 q6 (@nonneg G κ C E a c) q31 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) q32 :) :); have q36 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (leak b c)) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q4 q10 0 (leak b c) 11 rfl rfl) q2 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q29 :);
     (Tropic.Lin.finish q4 q10 true q6 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q4 _ 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
     (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0 (@Tropic.checked q4 q10 _ 11 rfl rfl) q34 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q18 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 (leak b c) 11 rfl rfl) (Classical.byContradiction q36) q18 (Tropic.Mag.twoMark q4 p) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q10 0 (leak b c) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) q17 q37 _ (Tropic.Mag.plus _ _ _ _ q20 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
   exact Classical.byContradiction q41)

theorem Below.inf (h : Below p a c) (k : Below p b d) : Below p (a ⊓ b) (c ⊓ d) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := leak (a ⊓ b) (c ⊓ d)
   let q7 := Tropic.Step.one q4
   let q8 := leak a c + leak b d
   let q9 := Tropic.Op.sub q4 q6 q8
   let q10 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak b d) (Tropic.fork q4 1 (fun h => q7) fun h => q6)) (Tropic.fork q4 3 (fun h => leak a c) (Tropic.fork q4 4 (fun h => q8) fun h =>
     q9)) }
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 3 (leak a c) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 (leak b d) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q8 11 rfl rfl) (@Eq.refl (Scale.R G) q8)
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 5 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) (Tropic.Op.subRow q4 q6 q8)
   have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
   have q17 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 (leak b d)) (Iff.refl (¬Grow p 1 (leak b d))) k
   have q19 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 (leak a c)) (Iff.refl (¬Grow p 1 (leak a c))) h
   have q22 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
   have q28 := @Iff.mp _ (Tropic.Good q4 true true q9) (Tropic.Op.leSub q4 q6 q8) (@leak_inf G κ C E a b c d)
   have q29 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q10 5 q9 11 rfl rfl) q28
   have q39 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
   have q41 := fun (q1 : ¬Below p (a ⊓ b) (c ⊓ d)) => have q16 := (fun (q15 : ¬Tropic.Cmp q4 p q7 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16)
     (Tropic.Step.cmp_z _ _ _ _ q17) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17)
     (Tropic.Mag.rootMark q4 p) :); have q24 := (fun (q14 : Tropic.Cmp q4 q5 q6 (leak a c)) => have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3
     (leak a c) 11 rfl rfl) q14 q18 (Tropic.Mag.twoMark q4 p) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 3 (leak a c) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) q19
     (Tropic.Step.cmp_link _ _ _ _ q14 q18) _ (Tropic.Mag.plus _ _ _ _ q20 _ q21) q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 3 (leak a c) 11 rfl rfl) q24 :);
     have q26 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q25 :); have q34 := (fun (q31 : Tropic.Good q4 true true q6) => have q32 := (Tropic.Step.sign_zero q4 q6 (@nonneg G κ C E (a ⊓ b)
     (c ⊓ d)) q31 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) q32 :) :); have q36 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (leak b d)) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q4 q10 0 (leak b d) 11 rfl rfl) q2 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q29 :);
     (Tropic.Lin.finish q4 q10 true q6 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q4 _ 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
     (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0 (@Tropic.checked q4 q10 _ 11 rfl rfl) q34 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q18 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 (leak b d) 11 rfl rfl) (Classical.byContradiction q36) q18 (Tropic.Mag.twoMark q4 p) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q10 0 (leak b d) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) q17 q37 _ (Tropic.Mag.plus _ _ _ _ q20 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
   exact Classical.byContradiction q41)

theorem Below.sup (h : Below p a c) (k : Below p b d) : Below p (a ⊔ b) (c ⊔ d) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := leak (a ⊔ b) (c ⊔ d)
   let q7 := Tropic.Step.one q4
   let q8 := leak a c + leak b d
   let q9 := Tropic.Op.sub q4 q6 q8
   let q10 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak b d) (Tropic.fork q4 1 (fun h => q7) fun h => q6)) (Tropic.fork q4 3 (fun h => leak a c) (Tropic.fork q4 4 (fun h => q8) fun h =>
     q9)) }
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 3 (leak a c) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 (leak b d) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q8 11 rfl rfl) (@Eq.refl (Scale.R G) q8)
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 5 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) (Tropic.Op.subRow q4 q6 q8)
   have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
   have q17 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 (leak b d)) (Iff.refl (¬Grow p 1 (leak b d))) k
   have q19 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 (leak a c)) (Iff.refl (¬Grow p 1 (leak a c))) h
   have q22 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
   have q28 := @Iff.mp _ (Tropic.Good q4 true true q9) (Tropic.Op.leSub q4 q6 q8) (@leak_sup G κ C E a b c d)
   have q29 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q10 5 q9 11 rfl rfl) q28
   have q39 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
   have q41 := fun (q1 : ¬Below p (a ⊔ b) (c ⊔ d)) => have q16 := (fun (q15 : ¬Tropic.Cmp q4 p q7 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16)
     (Tropic.Step.cmp_z _ _ _ _ q17) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17)
     (Tropic.Mag.rootMark q4 p) :); have q24 := (fun (q14 : Tropic.Cmp q4 q5 q6 (leak a c)) => have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3
     (leak a c) 11 rfl rfl) q14 q18 (Tropic.Mag.twoMark q4 p) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 3 (leak a c) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) q19
     (Tropic.Step.cmp_link _ _ _ _ q14 q18) _ (Tropic.Mag.plus _ _ _ _ q20 _ q21) q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 3 (leak a c) 11 rfl rfl) q24 :);
     have q26 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q25 :); have q34 := (fun (q31 : Tropic.Good q4 true true q6) => have q32 := (Tropic.Step.sign_zero q4 q6 (@nonneg G κ C E (a ⊔ b)
     (c ⊔ d)) q31 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) q32 :) :); have q36 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (leak b d)) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q4 q10 0 (leak b d) 11 rfl rfl) q2 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q29 :);
     (Tropic.Lin.finish q4 q10 true q6 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q4 _ 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
     (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0 (@Tropic.checked q4 q10 _ 11 rfl rfl) q34 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q18 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 (leak b d) 11 rfl rfl) (Classical.byContradiction q36) q18 (Tropic.Mag.twoMark q4 p) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q10 0 (leak b d) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) q17 q37 _ (Tropic.Mag.plus _ _ _ _ q20 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
   exact Classical.byContradiction q41)

def rough (E : Lab C) (p : G.R) : Setoid E.Cut where
  r a b := Below p a b ∧ Below p b a
  iseqv := ⟨fun _ => ⟨.refl _,.refl _⟩, fun h => h.symm,
    fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

end Cut

/-- Modular lattice of ensemble cuts modulo tiny leakage
at p (both directions). Order by one-way tiny leakage. Dimension
well defined through p and detects strict order along a chain. -/
def Wall (E : Lab C) (p : G.R) := Quotient (Cut.rough E p)
def wall (p : G.R) (a : E.Cut) : E.Wall p := Quotient.mk _ a

open Cut
variable {p : G.R}

theorem wall_eq {a b : E.Cut} :
    wall p a = wall p b ↔ Below p a b ∧ Below p b a :=
  Quotient.eq

theorem wall_rep (a : E.Wall p) : ∃ x, wall p x = a := Quotient.exists_rep a

@[elab_as_elim, cases_eliminator] theorem wall_induction
    {motive : E.Wall p → Prop} (a : E.Wall p) (wall : ∀ x, motive (wall p x)) : motive a :=
  Quotient.inductionOn a wall

instance : LE (E.Wall p) :=
  ⟨Quotient.lift₂ (Below p) (fun _ _ _ _ h k => propext
    ⟨fun g => h.2.trans (g.trans k.1), fun g => h.1.trans (g.trans k.2)⟩)⟩

section
local instance : Min (E.Wall p) :=
  ⟨Quotient.lift₂ (fun a b => wall p (a ⊓ b)) (fun _ _ _ _ h k =>
    wall_eq.mpr ⟨h.1.inf k.1,h.2.inf k.2⟩)⟩

local instance : Max (E.Wall p) :=
  ⟨Quotient.lift₂ (fun a b => wall p (a ⊔ b)) (fun _ _ _ _ h k =>
    wall_eq.mpr ⟨h.1.sup k.1,h.2.sup k.2⟩)⟩

theorem wall_le {a b : E.Cut} : wall p a ≤ wall p b ↔ Below p a b := .rfl

theorem wall_inf_aux (a b : E.Cut) : wall p (a ⊓ b) = wall p a ⊓ wall p b := rfl
theorem wall_sup_aux (a b : E.Cut) : wall p (a ⊔ b) = wall p a ⊔ wall p b := rfl

instance : Lattice (E.Wall p) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_refl := by intro a; cases a; exact wall_le.mpr (.refl _)
  le_antisymm := by intro a b; cases a; cases b; intro h k; exact wall_eq.mpr ⟨h,k⟩
  le_trans := by intro a b c; cases a; cases b; cases c; simp only [wall_le]; exact Below.trans
  inf_le_left := by intro a b; cases a; cases b; rw [← wall_inf_aux,wall_le]; exact below inf_le_left
  inf_le_right := by intro a b; cases a; cases b; rw [← wall_inf_aux,wall_le]; exact below inf_le_right
  le_sup_left := by intro a b; cases a; cases b; rw [← wall_sup_aux,wall_le]; exact below le_sup_left
  le_sup_right := by intro a b; cases a; cases b; rw [← wall_sup_aux,wall_le]; exact below le_sup_right
  le_inf := by
    intro a b c; cases a; cases b; cases c; simp only [← wall_inf_aux,wall_le]
    intro h k; simpa using h.inf k
  sup_le := by
    intro a b c; cases a; cases b; cases c; simp only [← wall_sup_aux,wall_le]
    intro h k; simpa using h.sup k

end

@[simp] theorem wall_inf (a b : E.Cut) : wall p (a ⊓ b) = wall p a ⊓ wall p b := rfl
@[simp] theorem wall_sup (a b : E.Cut) : wall p (a ⊔ b) = wall p a ⊔ wall p b := rfl

instance : BoundedOrder (E.Wall p) where
  top := wall p ⊤
  bot := wall p ⊥
  le_top := by intro a; cases a; exact wall_le.mpr (below le_top)
  bot_le := by intro a; cases a; exact wall_le.mpr (below bot_le)

@[simp] theorem wall_top : wall p (⊤ : E.Cut) = ⊤ := rfl
@[simp] theorem wall_bot : wall p (⊥ : E.Cut) = ⊥ := rfl

instance : IsModularLattice (E.Wall p) where
  sup_inf_le_assoc_of_le := by
    have e (x y z : E.Wall p) :
        (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ (x ⊔ z)) := by
      cases x; cases y; cases z
      simp only [← wall_inf,← wall_sup,wall_le]
      exact below (sup_inf_le_assoc_of_le _ le_sup_left)
    intro x y z h
    rw [← sup_eq_right.mpr h]
    exact e x y z

variable {a b : E.Cut}

theorem wall_mono (p : G.R) : Monotone (wall (E := E) p) :=
  fun _ _ h => wall_le.mpr (below h)

theorem wall_dim_le (h : wall p a ≤ wall p b) : a.dim ≤ₐ[p] b.dim := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Cut.dim a - Cut.dim b
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q4
   let q9 := Tropic.Op.sub q4 q7 q8
   let q10 := Tropic.Step.one q4
   let q11 := Tropic.Op.sub q4 (Cut.dim a) (Cut.dim b + leak a b)
   let q12 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => leak a b) fun h => q10) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h => q9) fun h => q6))) (Tropic.fork q4 7
     (Tropic.fork q4 5 (fun h => Cut.dim b) (Tropic.fork q4 6 (fun h => Cut.dim a) fun h => Tropic.Op.sub q4 q7 q6)) (Tropic.fork q4 8 (fun h => q8) (Tropic.fork q4 9 (fun h => Cut.dim b + leak a b) fun h => q11))) }
   have q13 := Tropic.spot_intro q4 q12 5 (Cut.dim b) 21 rfl rfl
   have q14 := Tropic.spot_intro q4 q12 6 (Cut.dim a) 21 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 4 q6 21 rfl rfl) _ _ q13 _ _ q14 (Tropic.Op.subRow q4 (Cut.dim a) (Cut.dim b))
   have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q12 7 _ 21 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 q6 21 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q7 21 rfl rfl) (Tropic.Op.subRow q4 q7 q6)
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q9 _ (@Tropic.spot_intro q4 q12 3 q9 21 rfl rfl) q8 _ (@Tropic.spot_intro q4 q12 8 q8 21 rfl rfl) q7 _ (Tropic.spot_intro q4 q12 2 q7 21 rfl rfl)
     (@Tropic.Op.subRow q4 q7 q8))) _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ q13 _ _ (@Tropic.spot_intro q4 q12 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 9 _ 21 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q12 q11 _
     (@Tropic.spot_intro q4 q12 10 q11 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 9 _ 21 rfl rfl) _ _ q14 (@Tropic.Op.subRow q4 _ _)))
   have q19 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
   have q20 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q8)
   have q21 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q12 8 q8 21 rfl rfl) q20
   have q22 := Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.spot (Nat.pow 21 8)) q21
   have q25 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q9 _ (@Tropic.spot_intro q4 q12 3 q9 21 rfl rfl) q8 _ (Tropic.spot_intro q4 q12 8 q8 21 rfl rfl) q7 _
     (Tropic.spot_intro q4 q12 2 q7 21 rfl rfl) (@Tropic.Op.subRow q4 q7 q8)))
   have q26 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q4 q12 8 q8 21 rfl rfl) rfl
   have q31 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 (leak a b)) (Iff.refl (¬Grow p 1 (leak a b))) (Iff.mp (@wall_le G κ C E p a b) h)
   have q40 := Tropic.Op.leSub q4 (Cut.dim a) (Cut.dim b + leak a b)
   have q41 := @Iff.mp _ (Tropic.Good q4 true true q11) q40 (@leak_dim G κ C E a b)
   have q42 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q12 10 q11 21 rfl rfl) q41
   have q56 := fun (q1 : ¬AlmostLE p (Cut.dim a) (Cut.dim b)) => have q30 := (fun (q29 : ¬Tropic.Cmp q4 p q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
     (Tropic.Step.cmp_z _ _ _ _ q31) :); have q34 := (fun (q24 : ¬Tropic.Cmp q4 q5 q7 q9) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 3 q9 21 rfl rfl) q24 :); have q28 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 21 8)) q26 (Tropic.Pack.spot (Nat.pow 21 3)) q27 :); (Tropic.Lin.finish q4 q12 false q7 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q4 q12 2 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
     (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q4 q12 _ 21 rfl rfl) q32 :) :); have q36 := (fun (q23 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q7 q6)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q34) q32 (Tropic.Op.maxComp q4 q6 q8 q23) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (@Tropic.spot_intro q4 q12 7 _ 21 rfl rfl) q37 :); have q48 := (fun (q45 : Tropic.Good q4 true true q9) => have q46 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q4 q6 q8) q45 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q34) q32 q46 :) :); have q50 := (fun (q2 : ¬Tropic.Cmp q4 q5 q9 (leak a b)) => have q39 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q12 0 (leak a b) 21 rfl rfl) q2 :);
     have q43 := (Tropic.Lin.plus q4 q12 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 7))) q38 _ q43 :); (Tropic.Lin.finish q4 q12 true q9 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q4 _ 3 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
     (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q44) 0
     (@Tropic.checked q4 q12 _ 21 rfl rfl) q48 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q51 :);
     have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q10 21 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q7 21 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q4 p) :);
     have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p q5 q7 _ (Tropic.spot_intro q4 q12 2 q7 21 rfl rfl) q9 _ (Tropic.spot_intro q4 q12 3 q9 21 rfl rfl) (Classical.byContradiction q34) q32
     (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q5 q9 _ (Tropic.spot_intro q4 q12 3 q9 21 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 (leak a b) 21 rfl rfl) (Classical.byContradiction q50) q51 (@Tropic.Mag.twoMark q4 p))) :);
     have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mp _ _ (@wall_le G κ C E p a b) h)) q52 _ q54
     (@Tropic.checked q4 q12 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :)
   exact Classical.byContradiction q56)

theorem wall_dim (h : wall p a = wall p b) : a.dim =ₐ[p] b.dim := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Cut.dim b - Cut.dim a
   let q6 := max q5 0
   let q7 := Tropic.Op.sub q4 q6 q5
   let q8 := Cut.dim a - Cut.dim b
   let q9 := max q8 0
   let q10 := Tropic.Step.one q4
   let q11 := Tropic.Step.zero q4
   let q12 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q10) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3 (fun h => q7) fun h => Cut.dim b))) (Tropic.fork q4 7
     (Tropic.fork q4 5 (fun h => Cut.dim a) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q9 q8) fun h => q5)) (Tropic.fork q4 8 (fun h => q6) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 q6 q11) fun h => q11))) }
   have q13 := Tropic.spot_intro q4 q12 4 (Cut.dim b) 21 rfl rfl
   have q14 := Tropic.spot_intro q4 q12 5 (Cut.dim a) 21 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 2 q8 21 rfl rfl) _ _ q13 _ _ q14 (Tropic.Op.subRow q4 (Cut.dim a) (Cut.dim b))
   have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 6 _ 21 rfl rfl) q8 _ (Tropic.spot_intro q4 q12 2 q8 21 rfl rfl) q9 _ (@Tropic.spot_intro q4 q12 0 q9 21 rfl rfl) (@Tropic.Op.subRow q4 q9 q8))
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 7 q5 21 rfl rfl) _ _ q14 _ _ q13 (Tropic.Op.subRow q4 (Cut.dim b) (Cut.dim a))
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q7 _ (@Tropic.spot_intro q4 q12 3 q7 21 rfl rfl) q5 _ (Tropic.spot_intro q4 q12 7 q5 21 rfl rfl) q6 _ (@Tropic.spot_intro q4 q12 8 q6 21 rfl rfl)
     (@Tropic.Op.subRow q4 q6 q5))) _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 9 _ 21 rfl rfl) q11 _ (@Tropic.spot_intro q4 q12 10 q11 21 rfl rfl) q6 _ (@Tropic.spot_intro q4 q12 8 q6 21 rfl rfl)
     (@Tropic.Op.subRow q4 q6 q11))
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
   have q20 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q11)
   have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q12 10 q11 21 rfl rfl) q20
   have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q21
   let q25 := Tropic.Step.two q4
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ q15) _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.rzNeg q4 q12 _ q17) _ (@Tropic.Lin.radd q4 q12 q7 _ (@Tropic.spot_intro q4 q12 3 q7 21 rfl rfl) q5 _
     (Tropic.spot_intro q4 q12 7 q5 21 rfl rfl) q6 _ (@Tropic.spot_intro q4 q12 8 q6 21 rfl rfl) (@Tropic.Op.subRow q4 q6 q5)))
   have q30 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 q6) (@Iff.refl _) (wall_dim_le (Eq.ge h))
   have q37 := Tropic.Lin.ofZero _ _ false q8 _ q26
   have q43 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q4 q12 6 _ 21 rfl rfl) (Tropic.Op.maxX q4 q8 q11)
   have q55 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 q9) (@Iff.refl _) (wall_dim_le (Eq.le h))
   have q56 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q58 := fun (q1 : ¬AlmostEq p (Cut.dim a) (Cut.dim b)) => have q29 := (fun (q28 : ¬Tropic.Cmp q4 p q10 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29)
     (Tropic.Step.cmp_z _ _ _ _ q30) :); have q33 := (fun (q27 : Tropic.Cmp q4 q25 q8 q6) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 8 q6 21 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q10 21 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@wall_dim_le G κ C E p b a (@Eq.ge _ _ _ _ h))) (Tropic.Step.cmp_link _ _ _ _ q27 q31) _ (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p p q10 _ (Tropic.spot_intro q4 q12 1 q10 21 rfl rfl) q8 _
     (Tropic.spot_intro q4 q12 2 q8 21 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) (@Tropic.Mag.rootMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q25 q8 _ (Tropic.spot_intro q4 q12 2 q8 21 rfl rfl) q6 _
     (Tropic.spot_intro q4 q12 8 q6 21 rfl rfl) q27 q31 (@Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q12 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q12 8 q6 21 rfl rfl) q33 :); have q39 := (fun (q24 : ¬Tropic.Cmp q4 q25 q8 q7) => have q35 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q12 3 q7 21 rfl rfl) q24 :);
     have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q35 :); (Tropic.Lin.finish q4 q12 false q8 true (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.spot_intro q4 q12 2 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q36) 0 (@Tropic.checked q4 q12 _ 21 rfl rfl) q31 :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q31 :);
     have q41 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q6 q11) true (Tropic.Op.maxComp q4 q5 q11 q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q4 q12 9 _ 21 rfl rfl) q41 :);
     have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q42 :); have q49 := (fun (q46 : Tropic.Good q4 true true q7) => have q47 := (Tropic.Step.sign_zero _ q7
     (Tropic.Op.maxX q4 q5 q11) q46 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q31 q47 :) :); have q51 := (fun (q2 : ¬Tropic.Promo q4 true q7 q9) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 0 q9 21 rfl rfl) q2 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q23 _ q44 :); (Tropic.Lin.finish q4 q12 true q7 true (Tropic.Pack.spot (Nat.pow 21 3))
     (@Tropic.spot_intro q4 _ 3 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot
     (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q45) 0 (@Tropic.checked q4 q12 _ 21 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q51) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q10 21 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q8 21 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30)
     (Tropic.Mag.rootMark q4 p) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p q25 q8 _ (Tropic.spot_intro q4 q12 2 q8 21 rfl rfl) q7 _ (Tropic.spot_intro q4 q12 3 q7 21 rfl rfl)
     (Classical.byContradiction q39) q31 (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q25 q7 _ (Tropic.spot_intro q4 q12 3 q7 21 rfl rfl) q9 _ (Tropic.spot_intro q4 q12 0 q9 21 rfl rfl) q52 q40 (@Tropic.Mag.twoMark q4 p))) :);
     have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q10 21 rfl rfl) q55 (Tropic.Step.cmp_link _ q25 _ _ q52 q40) _ q54 q56 :); (Tropic.Mag.finish _ _ q57 :)
   exact Classical.byContradiction q58)

set_option maxHeartbeats 4000000 in
theorem wall_eq_of_dim (h : wall p a ≤ wall p b) (k : b.dim ≤ₐ[p] a.dim) :
    wall p a = wall p b := by
  apply le_antisymm h
  rw [wall_le]
  have e := b.leak_def a
  rw [inf_comm] at e
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := leak b a
   have q7 := Tropic.Op.subRow q4 (Cut.dim b) (Cut.dim (a ⊓ b))
   have q8 := Tropic.spot_intro q4 ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim
                                        (a ⊓ b)) (Tropic.fork q4 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7 (fun h =>
     Cut.dim b - Cut.dim a) fun h => Cut.dim a)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11 (fun h =>
     Cut.dim a - Cut.dim (a ⊓ b)) fun h => Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) 3 (Cut.dim b - Cut.dim (a ⊓ b)) 25 rfl rfl
   have q9 := Tropic.spot_intro q4 ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim
                                        (a ⊓ b)) (Tropic.fork q4 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7 (fun h =>
     Cut.dim b - Cut.dim a) fun h => Cut.dim a)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11 (fun h =>
     Cut.dim a - Cut.dim (a ⊓ b)) fun h => Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) 4 (Cut.dim (a ⊓ b)) 25 rfl rfl
   have q10 := Tropic.spot_intro q4 ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim
                                         (a ⊓ b)) (Tropic.fork q4 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7
     (fun h => Cut.dim b - Cut.dim a) fun h => Cut.dim a)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11
     (fun h => Cut.dim a - Cut.dim (a ⊓ b)) fun h => Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) 5 (Cut.dim b) 25 rfl rfl
   have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q7)
   have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 25 rfl rfl) _ _ q8 q6 _ (@Tropic.spot_intro q4 _ 2 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 _)) _ (@Tropic.Lin.radd q4 _ _ _
     (@Tropic.spot_intro q4 _ 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 25 rfl rfl) _ _ q10 (@Tropic.Op.subRow q4 _ _))
   have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 11 _ 25 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro q4 _ 8 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 _ _
     (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 0 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 10 _ 25 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ q13
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12) _ q14
   have q16 := Tropic.spot_intro q4 ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim
                                         (a ⊓ b)) (Tropic.fork q4 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7
     (fun h => Cut.dim b - Cut.dim a) fun h => Cut.dim a)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11
     (fun h => Cut.dim a - Cut.dim (a ⊓ b)) fun h => Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) 6 (Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) 25 rfl rfl
   have q17 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q6 _) e)
   have q21 := @Iff.mp _ (¬Tropic.Cmp q4 p (Tropic.Step.one q4) (leak a b)) (Iff.refl (¬Grow p 1 (leak a b))) (Iff.mp (@wall_le G κ C E p a b) h)
   have q24 := Tropic.spot_intro q4 ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim
                                         (a ⊓ b)) (Tropic.fork q4 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7
     (fun h => Cut.dim b - Cut.dim a) fun h => Cut.dim a)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11
     (fun h => Cut.dim a - Cut.dim (a ⊓ b)) fun h => Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) 10 (max (Cut.dim b - Cut.dim a) 0) 25 rfl rfl
   have q25 := Tropic.spot_intro q4 ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim
                                         (a ⊓ b)) (Tropic.fork q4 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7
     (fun h => Cut.dim b - Cut.dim a) fun h => Cut.dim a)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11
     (fun h => Cut.dim a - Cut.dim (a ⊓ b)) fun h => Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) 1 (Tropic.Step.one q4) 25 rfl rfl
   have q26 := @Iff.mp _ (¬Tropic.Cmp q4 p (Tropic.Step.one q4) (max (Cut.dim b - Cut.dim a) 0)) (@Iff.refl _) k
   have q28 := Tropic.checked q4 ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim
                                      (a ⊓ b)) (Tropic.fork q4 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7 (fun h =>
     Cut.dim b - Cut.dim a) fun h => Cut.dim a)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11 (fun h =>
     Cut.dim a - Cut.dim (a ⊓ b)) fun h => Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2)))))) 25 rfl rfl
   have q33 := Tropic.spot_intro q4 ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim
                                         (a ⊓ b)) (Tropic.fork q4 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7
     (fun h => Cut.dim b - Cut.dim a) fun h => Cut.dim a)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11
     (fun h => Cut.dim a - Cut.dim (a ⊓ b)) fun h => Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) 12 (Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))) 25 rfl rfl
   have q34 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) (@leak_def G κ C E a b))
   have q35 := Tropic.spot_intro q4 ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim
                                         (a ⊓ b)) (Tropic.fork q4 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7
     (fun h => Cut.dim b - Cut.dim a) fun h => Cut.dim a)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11
     (fun h => Cut.dim a - Cut.dim (a ⊓ b)) fun h => Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) 0 (leak a b) 25 rfl rfl
   have q37 := Tropic.Op.maxX q4 (Cut.dim b - Cut.dim a) (Tropic.Step.zero q4)
   have q38 := Tropic.spot_intro q4 ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim
                                         (a ⊓ b)) (Tropic.fork q4 4 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7
     (fun h => Cut.dim b - Cut.dim a) fun h => Cut.dim a)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11
     (fun h => Cut.dim a - Cut.dim (a ⊓ b)) fun h => Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) 9 (Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) 25 rfl rfl
   have q48 := fun (q1 : ¬Below p b a) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 p (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20)
     (Tropic.Step.cmp_z _ _ _ _ q21) :); have q30 := (fun (q18 : Tropic.Promo q4 true q6 (max (Cut.dim b - Cut.dim a) 0)) => have q23 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q18) q22 :);
     have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ p p _ _ q25 q6 _ (@Tropic.spot_intro q4 _ 2 q6 25 rfl rfl) (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.rootMark q4 p)) _
     (@Tropic.Mag.weak q4 _ p q5 q6 _ (@Tropic.spot_intro q4 _ 2 q6 25 rfl rfl) _ _ q24 (Tropic.Step.promo_cmp _ _ _ _ q18) q22 (@Tropic.Mag.twoMark q4 p)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q25 q26 q23 _ q27 q28 :);
     (Tropic.Mag.finish _ _ q29 :) :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q16 q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q30) :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q15) _ q31 :); have q43 := (fun (q40 : Tropic.Good q4 true true q6) => have q41 := (Tropic.Step.sign_zero q4 q6
     (@nonneg G κ C E b a) q40 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) q41 :) :); have q45 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (leak a b)) => have q36 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q35 q2) (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q33 q34) :); have q39 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Lin.ofGood _ _ true q6 false _ _ q38 q37) _ q36 :); (Tropic.Lin.finish q4
     ({ base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => leak a b) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Cut.dim b - Cut.dim (a ⊓ b)) (Tropic.fork q4 4
          (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q6 (Cut.dim b - Cut.dim (a ⊓ b))) (Tropic.fork q4 7 (fun h => Cut.dim b - Cut.dim a) fun h => Cut.dim a))
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Cut.dim b - Cut.dim a) 0) (Cut.dim b - Cut.dim a)) fun h => max (Cut.dim b - Cut.dim a) 0) (Tropic.fork q4 11 (fun h => Cut.dim a - Cut.dim (a ⊓ b)) fun h =>
     Tropic.Op.sub q4 (leak a b) (Cut.dim a - Cut.dim (a ⊓ b))))) }) true q6 true (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro q4 _ 2 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 12)))))
     (Tropic.Lin.plus _ _ _ _ _ q32 _ q39) 0 (@Tropic.checked q4 _ _ 25 rfl rfl) q43 :) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q22 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mp _ _ (@wall_le G κ C E p a b) h)) q46 _ (@Tropic.Mag.plus q4 _ p _ (@Tropic.Mag.weak q4 _ p p _ _ q25 q6 _
     (@Tropic.spot_intro q4 _ 2 q6 25 rfl rfl) (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.rootMark q4 p)) _ (@Tropic.Mag.weak q4 _ p q5 q6 _ (@Tropic.spot_intro q4 _ 2 q6 25 rfl rfl) _ _ q35
     (Classical.byContradiction q45) q22 (@Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 _ _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

theorem wall_eq_iff (h : wall p a ≤ wall p b) :
    wall p a = wall p b ↔ a.dim =ₐ[p] b.dim :=
  ⟨wall_dim, fun k => wall_eq_of_dim h (by (set_option backward.isDefEq.respectTransparency false in
                                            have q3 := @Scale.instIsStrictOrderedRingR G
                                            let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                            let q5 := Cut.dim b - Cut.dim a
                                            let q6 := max q5 0
                                            let q7 := Tropic.Step.zero q4
                                            let q8 := Tropic.Op.sub q4 q6 q7
                                            let q9 := Tropic.Step.one q4
                                            let q10 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Cut.dim a - Cut.dim b) fun h => q9) (Tropic.fork q4 2 (fun h => q6) fun h => q8))
                                                                               (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => Cut.dim a) (Tropic.fork q4 6 (fun h => Cut.dim b) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q6 q5)
                                              fun h => q7))) }
                                            have q11 := Tropic.spot_intro q4 q10 5 (Cut.dim a) 17 rfl rfl
                                            have q12 := Tropic.spot_intro q4 q10 6 (Cut.dim b) 17 rfl rfl
                                            have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 4 q5 17 rfl rfl) _ _ q11 _ _ q12 (Tropic.Op.subRow q4 (Cut.dim b) (Cut.dim a))
                                            have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q10 7 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 17 rfl rfl)
                                              (Tropic.Op.subRow q4 q6 q5)
                                            have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                            have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q8 _ (@Tropic.spot_intro q4 q10 3 q8 17 rfl rfl) q7 _ (@Tropic.spot_intro q4 q10 8 q7 17 rfl rfl) q6 _
                                              (Tropic.spot_intro q4 q10 2 q6 17 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 0 _ 17 rfl rfl) _ _ q12 _ _ q11
                                              (@Tropic.Op.subRow q4 _ _)))
                                            have q17 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                            have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q7)
                                            have q19 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q10 8 q7 17 rfl rfl) q18
                                            have q20 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.spot (Nat.pow 17 8)) q19
                                            let q23 := Tropic.Step.two q4
                                            have q24 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q8 _ (@Tropic.spot_intro q4 q10 3 q8 17 rfl rfl) q7 _
                                              (Tropic.spot_intro q4 q10 8 q7 17 rfl rfl) q6 _ (Tropic.spot_intro q4 q10 2 q6 17 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)))
                                            have q25 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q10 8 q7 17 rfl rfl) rfl
                                            have q30 := @Iff.mp _ (¬Tropic.Cmp q4 p q9 (Cut.dim a - Cut.dim b)) (@Iff.refl _) k
                                            have q38 := Tropic.spot_intro q4 q10 0 (Cut.dim a - Cut.dim b) 17 rfl rfl
                                            have q50 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
                                            have q52 := fun (q1 : ¬AlmostLE p (Cut.dim b) (Cut.dim a)) => have q29 := (fun (q28 : ¬Tropic.Cmp q4 p q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) :); have q33 := (fun (q22 : ¬Tropic.Cmp q4 q23 q6 q8) => have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                              (Tropic.spot_intro q4 q10 3 q8 17 rfl rfl) q22 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q25 (Tropic.Pack.spot (Nat.pow 17 3)) q26 :);
                                              (Tropic.Lin.finish q4 q10 false q6 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q4 q10 2 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot
                                              (Nat.pow 17 3)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q4 q10 _ 17 rfl rfl) q31 :) :); have q35 := (fun (q21 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) =>
                                              Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 (Tropic.Op.maxComp q4 q5 q7 q21) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :);
                                              have q37 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q4 q10 7 _ 17 rfl rfl) q36 :); have q43 := (fun (q40 : Tropic.Good q4 true true q8) => have q41 := (Tropic.Step.sign_zero _ q8
                                              (Tropic.Op.maxY q4 q5 q7) q40 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 q41 :) :); have q45 := (fun (q2 : ¬Tropic.Promo q4 false q8 (Cut.dim a - Cut.dim b)) =>
                                              have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q37 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q2) :);
                                              (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q4 _ 3 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))))
                                              (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q39) 0
                                              (@Tropic.checked q4 q10 _ 17 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45) :); have q47 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q33) q31 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 17 rfl rfl)
                                              (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.rootMark q4 p) :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q4 q10 p _
                                              (@Tropic.Mag.weak q4 q10 p q23 q6 _ (Tropic.spot_intro q4 q10 2 q6 17 rfl rfl) q8 _ (Tropic.spot_intro q4 q10 3 q8 17 rfl rfl) (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q4 p)) _
                                              (@Tropic.Mag.weak q4 q10 p q23 q8 _ (Tropic.spot_intro q4 q10 3 q8 17 rfl rfl) _ _ q38 q46 q47 (@Tropic.Mag.twoMark q4 p))) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _
                                              (Tropic.spot_intro q4 q10 1 q9 17 rfl rfl) q30 (Tropic.Step.cmp_link _ q23 _ _ q46 q47) _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                            exact Classical.byContradiction q52))⟩

theorem wall_eq_bot : wall p a = ⊥ ↔ a.dim =ₐ[p] 0 := by
  rw [eq_comm, ← wall_bot,wall_eq_iff (wall_mono p bot_le),dim_bot]
  exact ⟨fun h => h.symm,fun h => h.symm⟩

theorem wall_eq_top : wall p a = ⊤ ↔ a.dim =ₐ[p] 1 := by
  rw [← wall_top,wall_eq_iff (wall_mono p le_top),dim_top]

end OAI.NumberTheory.RankCircuits.XTR.Lab
