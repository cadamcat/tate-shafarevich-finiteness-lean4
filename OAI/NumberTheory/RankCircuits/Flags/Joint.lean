-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Flags.Arena

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Joint

open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj} {X Y : V.Pt} (j : X.Apt Y)
variable {Z U : V.Pt} {a b : g.R} {f k : g.R → g.R → g.R} {p q : g.R → g.R → Prop}

theorem ae_mono (h : j.AE p) (imp : ∀ x y, p x y → q x y) : j.AE q :=
  j.mp h (j.of_all imp)

theorem ae_and : j.AE (fun x y => p x y ∧ q x y) ↔ j.AE p ∧ j.AE q :=
  ⟨fun h => ⟨j.ae_mono h (fun _ _ => And.left), j.ae_mono h (fun _ _ => And.right)⟩,
    fun h => j.mp h.2 (j.ae_mono h.1 (fun _ _ => And.intro))⟩

theorem rep_eq (hf : j.Rep Z f) (hk : j.Rep U k) :
    Z = U ↔ j.AE (fun x y => f x y = k x y) := by
  simp only [le_antisymm_iff,j.ae_and,j.rep_le hf hk,j.rep_le hk hf]

theorem rep_box (a : g.R) (hf : j.Rep Z f) :
    Z.box a ↔ j.AE (fun x y => |f x y| ≤ a) := by
  simp only [Pt.box,abs_le,j.ae_and,j.rep_le (j.rep_const _) hf,j.rep_le hf (j.rep_const _)]

theorem rep_zero : j.Rep 0 (fun _ _ => 0) := j.rep_const _

theorem rep_shift (a : g.R) (hf : j.Rep Z f) :
    j.Rep (Z.shift a) (fun x y => f x y + a) :=
  j.rep_add hf (j.rep_const a)

theorem rep_clip (a : g.R) (hf : j.Rep Z f) :
    j.Rep (Z.clip a) (fun x y => min (max (f x y) (-a)) a) :=
  j.rep_inf (j.rep_sup hf (j.rep_const _)) (j.rep_const _)

theorem rep_seg (t : g.R) (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Rep (Z.seg U t) (fun x y =>
      (1 - min (max t 0) 1) * f x y + min (max t 0) 1 * k x y) := by
  let s := min (max t 0) 1
  have pos : 0 ≤ s := le_min (le_max_right ..) zero_le_one
  have aux := j.rep_add (j.rep_smul (1-s) hf) (j.rep_smul s hk)
  rw [max_eq_left pos,max_eq_left (sub_nonneg.mpr (min_le_right ..))] at aux
  exact aux

theorem stat_eq (hf : j.Stat a f) (hk : j.Stat b k)
    (h : j.AE (fun x y => f x y = k x y)) : a = b :=
  (j.stat_le hf hk (j.ae_mono h (fun _ _ => Eq.le))).antisymm
    (j.stat_le hk hf (j.ae_mono h (fun _ _ => Eq.ge)))

theorem stat_zero : j.Stat 0 (fun _ _ => 0) := by
  simpa using j.stat_mul 0 j.stat_mass

theorem stat_const (m : V.mass = 1) (t : g.R) : j.Stat t (fun _ _ => t) := by
  simpa only [m,mul_one] using j.stat_mul t j.stat_mass

theorem stat_mul_right (b : g.R) (hf : j.Stat a f) :
    j.Stat (a*b) (fun x y => f x y * b) := by
  simpa only [mul_comm b] using j.stat_mul b hf

theorem stat_div (b : g.R) (hf : j.Stat a f) :
    j.Stat (a/b) (fun x y => f x y / b) := by
  simpa only [div_eq_mul_inv] using j.stat_mul_right b⁻¹ hf

theorem stat_neg (hf : j.Stat a f) : j.Stat (-a) (fun x y => -f x y) := by
  simpa using j.stat_mul (-1) hf

theorem stat_sub (hf : j.Stat a f) (hk : j.Stat b k) :
    j.Stat (a-b) (fun x y => f x y - k x y) := by
  simpa only [sub_eq_add_neg] using j.stat_add hf (j.stat_neg hk)

theorem stat_tr (hf : j.Rep Z f) : j.Stat Z.tr f := by
  simpa only [mul_one,Pt.tr] using j.stat_pair hf (j.rep_const 1)

theorem stat_d (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.d U ^ 2) (fun x y => (f x y - k x y)^2) := by
  let a := Z.pair Z + U.pair U - 2 * Z.pair U
  have s : j.Stat a (fun x y => (f x y - k x y)^2) := by
    have := j.stat_sub (j.stat_add (j.stat_pair hf hf) (j.stat_pair hk hk))
      (j.stat_mul 2 (j.stat_pair hf hk))
    convert this using 1
    ext
    ring
  have n := j.stat_le j.stat_zero s (j.of_all (fun _ _ => sq_nonneg _))
  change j.Stat (a.sqrt ^ 2) _
  rwa [a.sqrt_props.2,max_eq_left n]

theorem stat_norm (hf : j.Rep Z f) :
    j.Stat (Z.norm ^ 2) (fun x y => f x y ^ 2) := by
  simpa only [sub_zero,Pt.norm] using j.stat_d hf j.rep_zero

private theorem hinge (x y a : g.R) :
    max (x+a) y - y = max (x-y+a) 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := x + a
   let q3 := max q2 y
   let q4 := x - y + a
   let q5 := max q4 0
   have q6 := @Scale.instIsStrictOrderedRingR g
   let q7 : Tropic.Kit := { K := Scale.R g, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := Tropic.Op.sub q7 q3 q2
   let q9 := Tropic.Op.sub q7 q3 y
   let q10 := Tropic.Op.sub q7 q5 q4
   let q11 := Tropic.Step.zero q7
   let q12 := Tropic.Op.sub q7 q9 q5
   let q13 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => x) (Tropic.fork q7 1 (fun h => a) fun h => q2)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q8) fun h => q3)
                                      (Tropic.fork q7 5 (fun h => q9) fun h => y))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => x - y) (Tropic.fork q7 8 (fun h => q4) fun h => q10)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q5)
     fun h => Tropic.Op.sub q7 q5 q11) (Tropic.fork q7 12 (fun h => q11) fun h => q12))) }
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 3 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q2 27 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q3 27 rfl rfl) (Tropic.Op.subRow q7 q3 q2)
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 5 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 y 27 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q3 27 rfl rfl) (Tropic.Op.subRow q7 q3 y)
   have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 0 x 27 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 a 27 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q2 27 rfl rfl) rfl
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 7 (x - y) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 y 27 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 x 27 rfl rfl) (Tropic.Op.subRow q7 x y)
   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (Tropic.spot_intro q7 q13 7 (x - y) 27 rfl rfl) a _ (Tropic.spot_intro q7 q13 1 a 27 rfl rfl) q4 _
     (@Tropic.spot_intro q7 q13 8 q4 27 rfl rfl) rfl))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q10 _ (@Tropic.spot_intro q7 q13 9 q10 27 rfl rfl) q4 _ (@Tropic.spot_intro q7 q13 8 q4 27 rfl rfl) q5 _
     (@Tropic.spot_intro q7 q13 10 q5 27 rfl rfl) (@Tropic.Op.subRow q7 q5 q4))) _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 11 _ 27 rfl rfl) q11 _ (@Tropic.spot_intro q7 q13 12 q11 27 rfl rfl) q5 _
     (@Tropic.spot_intro q7 q13 10 q5 27 rfl rfl) (@Tropic.Op.subRow q7 q5 q11))
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q16) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
   have q22 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R g) q11)
   have q23 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q13 12 q11 27 rfl rfl) q22
   have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q23
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 11 _ 27 rfl rfl) q11 _ (Tropic.spot_intro q7 q13 12 q11 27 rfl rfl) q5 _ (@Tropic.spot_intro q7 q13 10 q5 27 rfl rfl)
     (@Tropic.Op.subRow q7 q5 q11))) _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q12 _ (Tropic.spot_intro q7 q13 13 q12 27 rfl rfl) q5 _ (@Tropic.spot_intro q7 q13 10 q5 27 rfl rfl) q9 _ (Tropic.spot_intro q7 q13 5 q9 27 rfl rfl)
     (@Tropic.Op.subRow q7 q9 q5)))
   have q27 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q7 q13 12 q11 27 rfl rfl) rfl
   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q26) (Tropic.Pack.spot (Nat.pow 27 12)) q27
   let q31 := Tropic.Step.two q7
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 9 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q13 8 q4 27 rfl rfl) _ _ (Tropic.spot_intro q7 q13 10 q5 27 rfl rfl) (Tropic.Op.subRow q7 q5 q4)
   have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 11 _ 27 rfl rfl) q11 _ (Tropic.spot_intro q7 q13 12 q11 27 rfl rfl) q5 _
     (Tropic.spot_intro q7 q13 10 q5 27 rfl rfl) (@Tropic.Op.subRow q7 q5 q11)))
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.rzNeg q7 q13 _ q18) _ (@Tropic.Lin.radd q7 q13 _ _ (Tropic.spot_intro q7 q13 7 (x - y) 27 rfl rfl) a _ (Tropic.spot_intro q7 q13 1 a 27 rfl rfl) q4 _
     (@Tropic.spot_intro q7 q13 8 q4 27 rfl rfl) rfl)) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.rzNeg q7 q13 _ q17) _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.rzNeg q7 q13 _ q14) _ q15)) _ q34
   have q36 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R g) q11)
   have q37 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q13 12 q11 27 rfl rfl) q36
   have q38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q35) (Tropic.Pack.spot (Nat.pow 27 12)) q37
   have q42 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q7 q13 11 _ 27 rfl rfl) (Tropic.Op.maxY q7 q4 q11)
   have q60 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q7 q13 9 q10 27 rfl rfl) (Tropic.Op.maxX q7 q4 q11)
   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ q32) _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q12 _ (Tropic.spot_intro q7 q13 13 q12 27 rfl rfl) q5 _ (Tropic.spot_intro q7 q13 10 q5 27 rfl rfl) q9 _
     (Tropic.spot_intro q7 q13 5 q9 27 rfl rfl) (@Tropic.Op.subRow q7 q9 q5)))
   have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q16) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q62)
   have q86 := fun (q1 : ¬q3 - y = q5) => have q55 := (fun (q53 : Tropic.Good q7 false false q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q7 q9 q5) q53) :); have q57 := (fun (q25 : ¬Tropic.Good q7 false false q8) =>
     have q29 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q7 q13 5 q9 27 rfl rfl) (Tropic.Op.maxComp q7 q2 y q25) :); have q39 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q7 q2 y q25) :);
     have q40 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q13 5 q9 27 rfl rfl) q39 :); have q47 := (fun (q45 : Tropic.Good q7 true true q8) => have q46 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q7 q2 y) q45 :);
     (q25 q46 :) :); have q49 := (fun (q30 : ¬Tropic.Cmp q7 q31 q8 q10) => have q41 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q13 9 q10 27 rfl rfl) q30 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 9))) q41 (Tropic.Pack.spot (Nat.pow 27 11)) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q40 _ q43 :); (Tropic.Lin.finish q7 q13 true q8 true
     (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q7 q13 3 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
     (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
     (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 10)))))))) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))
     (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q44) 0 (@Tropic.checked q7 q13 _ 27 rfl rfl) q47 :) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q25 :);
     have q51 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (@Tropic.spot_intro q7 q13 11 _ 27 rfl rfl) (Tropic.Op.maxComp q7 q4 q11 q50) :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q29
     (Tropic.Pack.spot (Nat.pow 27 11)) q51 :); (Tropic.Lin.finish q7 q13 false q12 true (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro q7 q13 13 q12 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.spot
     (Nat.pow 27 11)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q52) 0 (@Tropic.checked q7 q13 _ 27 rfl rfl) q55 :) :); have q58 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q57) :); have q59 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (Tropic.spot_intro q7 q13 3 q8 27 rfl rfl) q58 :); have q66 := (fun (q64 : Tropic.Cmp q7 q31 q12 q8) => Tropic.Step.cmp_link _ _ _ _ q64 q55 (Classical.byContradiction q57) :); have q67 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q13 3 q8 27 rfl rfl) q66 :); have q72 := (fun (q61 : ¬Tropic.Cmp q7 q31 q12 q10) => have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q13 9 q10 27 rfl rfl) q61 :);
     have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q67 (Tropic.Pack.spot (Nat.pow 27 9)) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q63) _ q69 :);
     (Tropic.Lin.finish q7 q13 false q12 true (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro q7 q13 13 q12 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.spot (Nat.pow 27 9)))) q70 0 (@Tropic.checked q7 q13 _ 27 rfl rfl) q55 :) :);
     have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q55 :); have q74 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q5 q11) true (Tropic.Op.maxComp q7 q4 q11 q73) :); have q75 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (@Tropic.spot_intro q7 q13 11 _ 27 rfl rfl) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q59 _ q76 :); have q81 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (@Tropic.spot_intro q7 q13 11 _ 27 rfl rfl) (Tropic.Op.maxComp q7 q4 q11 q73) :); have q84 := (fun
     (q78 : Tropic.Good q7 true true q9) => have q79 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q7 q2 y) q78 :); have q80 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q7 q13 5 q9 27 rfl rfl) q79 :);
     have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q80 (Tropic.Pack.spot (Nat.pow 27 11)) q81 :); (Tropic.Lin.finish q7 q13 false q12 true (Tropic.Pack.spot (Nat.pow 27 13))
     (Tropic.spot_intro q7 q13 13 q12 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 5)))))) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q82) 0
     (@Tropic.checked q7 q13 _ 27 rfl rfl) q55 :) :); (Tropic.Lin.finish q7 q13 true q9 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 27 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q77) 0 (@Tropic.checked q7 q13 _ 27 rfl rfl) q84 :)
   exact Classical.byContradiction q86)

theorem stat_owe (a : g.R) (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.owe U a) (fun x y => max (f x y - k x y + a) 0) := by
  simpa only [hinge,Pt.owe] using
    j.stat_sub (j.stat_tr (j.rep_sup (j.rep_shift a hf) hk)) (j.stat_tr hk)

theorem stat_tail (a : g.R) (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.tail U a ^ 2) (fun x y => max (f x y - k x y + a) 0 ^ 2) := by
  simpa only [hinge,Pt.tail] using j.stat_d (j.rep_sup (j.rep_shift a hf) hk) hk

theorem stat_d₁ (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.d₁ U) (fun x y => |f x y - k x y|) := by
  unfold Pt.d₁
  convert j.stat_add (j.stat_owe 0 hf hk) (j.stat_owe 0 hk hf) using 1
  ext
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := f qi1 qi2 - k qi1 qi2
   let q3 := |q2|
   let q4 := q2 + 0
   let q5 := max q4 0
   let q6 := k qi1 qi2 - f qi1 qi2 + 0
   let q7 := max q6 0
   let q8 := q5 + q7
   have q9 := @Scale.instIsStrictOrderedRingR g
   let q10 : Tropic.Kit := { K := Scale.R g, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }
   let q11 := Tropic.Step.zero q10
   let q12 := Tropic.Op.sub q10 q5 q4
   let q13 := Tropic.Op.sub q10 q5 q11
   let q14 := Tropic.Op.sub q10 q7 q6
   let q15 := Tropic.Op.sub q10 q7 q11
   let q16 := Tropic.Op.sub q10 q3 (Tropic.Op.neg q10 q2)
   let q17 := Tropic.Op.sub q10 q3 q8
   let q18 := Tropic.Op.sub q10 q3 q2
   let q19 : (Tropic.Basis q10) := { base := 45, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q2) fun h => k qi1 qi2) (Tropic.fork q10 2 (fun h => f qi1 qi2) fun h => q11)) (Tropic.fork q10 5
                                       (Tropic.fork q10 4 (fun h => q4) fun h => q12) (Tropic.fork q10 6 (fun h => q5) (Tropic.fork q10 7 (fun h => q13) fun h => k qi1 qi2 - f qi1 qi2)))) (Tropic.fork q10 13 (Tropic.fork q10 10
     (Tropic.fork q10 9 (fun h => q6) fun h => q14) (Tropic.fork q10 11 (fun h => q7) (Tropic.fork q10 12 (fun h => q15) fun h => Tropic.Op.neg q10 q2))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => q16) fun h => q3)
     (Tropic.fork q10 16 (fun h => q8) (Tropic.fork q10 17 (fun h => q17) fun h => q18)))) }
   have q20 := Tropic.spot_intro q10 q19 1 (k qi1 qi2) 45 rfl rfl
   have q21 := Tropic.spot_intro q10 q19 2 (f qi1 qi2) 45 rfl rfl
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 0 q2 45 rfl rfl) _ _ q20 _ _ q21 (Tropic.Op.subRow q10 (f qi1 qi2) (k qi1 qi2))
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 0 q2 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 4 q4 45 rfl rfl) rfl
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 5 q12 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 4 q4 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 6 q5 45 rfl rfl) (Tropic.Op.subRow q10 q5 q4)
   have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q13 _ (@Tropic.spot_intro q10 q19 7 q13 45 rfl rfl) q11 _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) q5 _
     (Tropic.spot_intro q10 q19 6 q5 45 rfl rfl) (@Tropic.Op.subRow q10 q5 q11)))
   have q27 := Tropic.spot_intro q10 q19 8 (k qi1 qi2 - f qi1 qi2) 45 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 9 q6 45 rfl rfl) rfl
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 8 _ 45 rfl rfl) _ _ q21 _ _ q20 (@Tropic.Op.subRow q10 _ _))) _ q28
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 10 q14 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 9 q6 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 11 q7 45 rfl rfl) (Tropic.Op.subRow q10 q7 q6)
   have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q15 _ (@Tropic.spot_intro q10 q19 12 q15 45 rfl rfl) q11 _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) q7 _
     (Tropic.spot_intro q10 q19 11 q7 45 rfl rfl) (@Tropic.Op.subRow q10 q7 q11)))
   have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
   have q34 := Tropic.spot_intro q10 q19 13 (Tropic.Op.neg q10 q2) 45 rfl rfl
   have q35 := Tropic.Lin.radd _ _ _ _ q34 _ _ (Tropic.spot_intro q10 q19 0 q2 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) (Tropic.Op.negRow q10 q2)
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 18 q18 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 0 q2 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 15 q3 45 rfl rfl) (Tropic.Op.subRow q10 q3 q2)
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q16 _ (Tropic.spot_intro q10 q19 14 q16 45 rfl rfl) _ _ q34 q3 _ (Tropic.spot_intro q10 q19 15 q3 45 rfl rfl) (@Tropic.Op.subRow q10 q3 _)))
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q19 _ (@Tropic.Lin.rzNeg q10 q19 _ q25) 2) _ (@Tropic.Lin.rzTimes q10 q19 _ (@Tropic.Lin.radd q10 q19 q13 _ (@Tropic.spot_intro q10 q19 7 q13 45 rfl rfl) q11 _
     (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) q5 _ (Tropic.spot_intro q10 q19 6 q5 45 rfl rfl) (@Tropic.Op.subRow q10 q5 q11)) 2)
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q19 _ (@Tropic.Lin.rzNeg q10 q19 _ q23) 2) _ q38
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37) _ q39
   have q41 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R g) q11)
   have q42 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) q41
   have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q40) (Tropic.Pack.spot (Nat.pow 45 3)) q42
   have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 7 q13 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 6 q5 45 rfl rfl) (Tropic.Op.subRow q10 q5 q11)
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q16 _ (Tropic.spot_intro q10 q19 14 q16 45 rfl rfl) _ _ q34 q3 _ (Tropic.spot_intro q10 q19 15 q3 45 rfl rfl) (@Tropic.Op.subRow q10 q3 _))) _ q45
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q19 _ (Tropic.Lin.rzNeg _ _ _ q22) _ q35) _ q46
   have q48 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.radd q10 q19 q5 _ (Tropic.spot_intro q10 q19 6 q5 45 rfl rfl) q7 _ (Tropic.spot_intro q10 q19 11 q7 45 rfl rfl) q8 _
     (@Tropic.spot_intro q10 q19 16 q8 45 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q19 q17 _ (Tropic.spot_intro q10 q19 17 q17 45 rfl rfl) q8 _ (@Tropic.spot_intro q10 q19 16 q8 45 rfl rfl) q3 _ (Tropic.spot_intro q10 q19 15 q3 45 rfl rfl)
     (@Tropic.Op.subRow q10 q3 q8)))
   have q49 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q48)
   have q50 := Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) rfl
   have q51 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q17 _ q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) q50
   let q55 := Tropic.Step.two q10
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ q35) _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.rzNeg q10 q19 _ q36) _ (@Tropic.Lin.radd q10 q19 q16 _ (Tropic.spot_intro q10 q19 14 q16 45 rfl rfl) _ _ q34 q3 _
     (Tropic.spot_intro q10 q19 15 q3 45 rfl rfl) (@Tropic.Op.subRow q10 q3 _)))
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q19 _ q23 2) _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.rzTimes q10 q19 _ q25 2) _ (@Tropic.Lin.rzTimes q10 q19 _ (@Tropic.Lin.rzNeg q10 q19 _ q45) 2))
   have q58 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57)
   have q59 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R g) q11)
   have q60 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) q59
   have q61 := Tropic.Lin.plus _ _ _ _ _ q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) q60
   have q65 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q10 q19 7 q13 45 rfl rfl) (Tropic.Op.maxY q10 q4 q11)
   have q66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 7)) q65 2
   have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ q27 _ _ q21 _ _ q20 (@Tropic.Op.subRow q10 _ _)) _ (@Tropic.Lin.rzNeg q10 q19 _ q28)) _ (@Tropic.Lin.rzPlus q10 q19 _
     (@Tropic.Lin.rzNeg q10 q19 _ q30) _ (@Tropic.Lin.radd q10 q19 q15 _ (@Tropic.spot_intro q10 q19 12 q15 45 rfl rfl) q11 _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) q7 _ (Tropic.spot_intro q10 q19 11 q7 45 rfl rfl)
     (@Tropic.Op.subRow q10 q7 q11)))
   have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.rzPlus q10 q19 _ q22 _ (@Tropic.Lin.rzNeg q10 q19 _ q23)) _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.rzNeg q10 q19 _ q25) _ q45)) _ q77
   have q82 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q10 q19 10 q14 45 rfl rfl) (Tropic.Op.maxX q10 q6 q11)
   have q103 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q10 q19 5 q12 45 rfl rfl) (Tropic.Op.maxX q10 q4 q11)
   have q104 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 5)) q103 2
   have q122 := Tropic.checked q10 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot
     (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) 1))) 45 rfl rfl
   have q139 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 12 q15 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 q11 45 rfl rfl) _ _ (Tropic.spot_intro q10 q19 11 q7 45 rfl rfl) (Tropic.Op.subRow q10 q7 q11)
   have q140 := Tropic.Lin.rzPlus _ _ _ q139 _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.radd q10 q19 q5 _ (Tropic.spot_intro q10 q19 6 q5 45 rfl rfl) q7 _ (Tropic.spot_intro q10 q19 11 q7 45 rfl rfl) q8 _
     (@Tropic.spot_intro q10 q19 16 q8 45 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q19 q17 _ (Tropic.spot_intro q10 q19 17 q17 45 rfl rfl) q8 _ (@Tropic.spot_intro q10 q19 16 q8 45 rfl rfl) q3 _ (Tropic.spot_intro q10 q19 15 q3 45 rfl rfl)
     (@Tropic.Op.subRow q10 q3 q8)))
   have q141 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.rzNeg q10 q19 _ q36) _ (@Tropic.Lin.rzPlus q10 q19 _ q23 _ q25)) _ q140
   have q142 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) q50 2
   have q143 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q17 _ q141) _ q142
   have q161 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q10 q19 12 q15 45 rfl rfl) (Tropic.Op.maxY q10 q6 q11)
   have q165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q19 _ (Tropic.Lin.rzNeg _ _ _ q22) _ (@Tropic.Lin.rzNeg q10 q19 _ q36)) _ (@Tropic.Lin.rzPlus q10 q19 _ (@Tropic.Lin.rzTimes q10 q19 _ q23 2) _ (@Tropic.Lin.rzPlus q10 q19 _
     (@Tropic.Lin.rzTimes q10 q19 _ q25 2) _ (@Tropic.Lin.rzNeg q10 q19 _ q45)))
   have q166 := Tropic.Lin.rzPlus _ _ _ q165 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q48)
   have q184 := fun (q1 : ¬q3 = q8) => have q98 := (fun (q96 : Tropic.Good q10 false false q17) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q10 q3 q8) q96) :); have q100 := (fun (q44 : ¬Tropic.Good q10 false false q18) =>
     have q52 := (Tropic.Op.maxComp q10 q2 (Tropic.Op.neg q10 q2) q44 :); have q53 := (Tropic.Lin.ofGood _ _ false q17 false _ _ (Tropic.spot_intro q10 q19 14 q16 45 rfl rfl) q52 :); have q62 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
     (Tropic.spot_intro q10 q19 14 q16 45 rfl rfl) (Tropic.Step.of_zero _ q16 true q52) :); have q70 := (fun (q68 : Tropic.Good q10 true true q18) => have q69 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxX q10 q2
     (Tropic.Op.neg q10 q2)) q68 :); (q44 q69 :) :); have q72 := (fun (q54 : ¬Tropic.Cmp q10 q55 q18 q12) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q19 5 q12 45 rfl rfl) q54 :);
     have q64 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) q63 2 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) q62 _
     (Tropic.Lin.plus _ _ _ _ _ q64 _ q66) :); (Tropic.Lin.finish q10 q19 true q18 true (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q10 q19 18 q18 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot
     (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 6)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))))) 2))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) 2)
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 7)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q67) 0 (@Tropic.checked q10 q19 _ 45 rfl rfl) q70 :) :); have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q44 :);
     have q74 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q10 q19 7 q13 45 rfl rfl) (Tropic.Op.maxComp q10 q4 q11 q73) :); have q79 := (Tropic.Step.of_zero _ q13 true (Tropic.Op.maxComp q10 q4 q11 q73) :);
     have q80 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q10 q19 7 q13 45 rfl rfl) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q78) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 7))) q80 :); have q88 := (fun (q85 : Tropic.Good q10 true true q12) => have q86 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxX q10 q4 q11) q85 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q72) q44 q86 :) :); have q90 := (fun (q76 : ¬Tropic.Cmp q10 q55 q12 q15) => have q83 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q19 12 q15 45 rfl rfl) q76 :);
     have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 10)) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q83 :); (Tropic.Lin.finish q10 q19 true q12 true (Tropic.Pack.spot (Nat.pow 45 5))
     (Tropic.spot_intro q10 q19 5 q12 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot
     (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q84) 0 (@Tropic.checked q10 q19 _ 45 rfl rfl) q88 :) :); have q92 := (fun
     (q75 : ¬Tropic.Good q10 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q90) q73 (Tropic.Op.maxComp q10 q6 q11 q75) :); have q93 := (Tropic.Lin.ofGood _ _ false q17 true _ _
     (Tropic.spot_intro q10 q19 10 q14 45 rfl rfl) (Classical.byContradiction q92) :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) q74 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 10))) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 14)) q53 _ q94 :); (Tropic.Lin.finish q10 q19 false q17 false (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.spot_intro q10 q19 17 q17 45 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7))
     (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot
     (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 16)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q95) 0 (@Tropic.checked q10 q19 _ 45 rfl rfl) q98 :) :); have q101 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q100) :); have q102 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q19 18 q18 45 rfl rfl) q101 :); have q133 := (fun (q33 : ¬Tropic.Good q10 false false q12) =>
     have q105 := (Tropic.Step.of_zero _ q13 true (Tropic.Op.maxComp q10 q4 q11 q33) :); have q106 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q19 7 q13 45 rfl rfl) q105 :); have q107 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) q106 2 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) q102 _ (Tropic.Lin.plus _ _ _ _ _ q104 _ q107) :);
     have q112 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q10 q19 7 q13 45 rfl rfl) (Tropic.Op.maxComp q10 q4 q11 q33) :); have q117 := (fun (q115 : Tropic.Good q10 true true q12) =>
     have q116 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxX q10 q4 q11) q115 :); (q33 q116 :) :); have q120 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q10 q19 7 q13 45 rfl rfl) q105 :);
     have q121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) q120 :); have q124 := (fun (q114 : ¬Tropic.Cmp q10 q55 q12 q15) =>
     have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q19 12 q15 45 rfl rfl) q114 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 10)) q82 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 12))) q118 :); (Tropic.Lin.finish q10 q19 true q12 true (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.spot_intro q10 q19 5 q12 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5))
     (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))))
     (Tropic.Lin.plus _ _ _ _ _ q121 _ q119) 0 q122 q117 :) :); have q126 := (fun (q113 : ¬Tropic.Good q10 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) q33 (Tropic.Op.maxComp q10 q6 q11 q113) :);
     have q127 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q10 q19 10 q14 45 rfl rfl) (Classical.byContradiction q126) :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) q112
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) q127 :); have q131 := (fun (q109 : Tropic.Good q10 true true q16) => have q110 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q10 q2 (Tropic.Op.neg q10 q2)) q109 :);
     have q111 := (Tropic.Lin.ofGood _ _ false q17 false _ _ (Tropic.spot_intro q10 q19 14 q16 45 rfl rfl) q110 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 14)) q111 _ q128 :);
     (Tropic.Lin.finish q10 q19 false q17 false (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.spot_intro q10 q19 17 q17 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13))
     (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot
     (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))))))
     (Tropic.Lin.plus _ _ _ _ _ q51 _ q129) 0 (@Tropic.checked q10 q19 _ 45 rfl rfl) q98 :) :); (Tropic.Lin.finish q10 q19 true q16 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q10 q19 14 q16 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
     (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot
     (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 6)))) 2)))) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 5)) 2) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q108) 0 (@Tropic.checked q10 q19 _ 45 rfl rfl) q131 :) :); have q134 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q133) :);
     have q135 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q10 q19 5 q12 45 rfl rfl) q134 :); have q136 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q32) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 5))) q135 :); have q146 := (fun (q144 : Tropic.Cmp q10 q55 q17 q18) => Tropic.Step.cmp_link _ _ _ _ q144 q98 (Classical.byContradiction q100) :); have q147 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q10 q19 18 q18 45 rfl rfl) q146 :); have q150 := (fun (q148 : Tropic.Cmp q10 q55 q17 q12) => Tropic.Step.cmp_link _ _ _ _ q148 q98 (Classical.byContradiction q133) :);
     have q151 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q19 5 q12 45 rfl rfl) q150 :); have q156 := (fun (q138 : ¬Tropic.Cmp q10 q55 q17 q15) => have q152 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q10 q19 12 q15 45 rfl rfl) q138 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) q151 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q152 :);
     have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 18)) q147 _ q153 :); (Tropic.Lin.finish q10 q19 false q17 false (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.spot_intro q10 q19 17 q17 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))))
     (Tropic.Lin.plus _ _ _ _ _ q143 _ q154) 0 (@Tropic.checked q10 q19 _ 45 rfl rfl) q98 :) :); have q158 := (fun (q137 : ¬Tropic.Good q10 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q156) q98
     (Tropic.Op.maxComp q10 q6 q11 q137) :); have q159 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q158) :); have q160 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q10 q19 10 q14 45 rfl rfl) q159 :);
     have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) q160 (Tropic.Pack.spot (Nat.pow 45 12)) q161 :); have q167 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q10 q19 18 q18 45 rfl rfl)
     (Classical.byContradiction q100) :); have q168 := (Tropic.Lin.plus _ _ _ _ _ q142 (Tropic.Pack.spot (Nat.pow 45 18)) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q17 _ q166) _ q168 :);
     have q170 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) q151 2 :); have q174 := (fun (q172 : Tropic.Cmp q10 q55 q17 q14) => Tropic.Step.cmp_link _ _ _ _ q172 q98 (Classical.byContradiction q158) :);
     have q175 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q19 10 q14 45 rfl rfl) q174 :); have q179 := (fun (q164 : ¬Tropic.Cmp q10 q55 q17 q13) => have q171 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q10 q19 7 q13 45 rfl rfl) q164 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 7)) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) q175 :);
     have q177 := (Tropic.Lin.plus _ _ _ _ _ q169 _ (Tropic.Lin.plus _ _ _ _ _ q170 _ q176) :); (Tropic.Lin.finish q10 q19 false q17 false (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.spot_intro q10 q19 17 q17 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7))
     (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot
     (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 16)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) 2) (Tropic.Pack.spot (Nat.pow 45 18)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))))) q177 0 (@Tropic.checked q10 q19 _ 45 rfl rfl) q98 :) :);
     have q182 := (fun (q163 : Tropic.Good q10 true true q13) => have q180 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q10 q4 q11) q163 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q179) q98 q180 :) :);
     (Tropic.Lin.finish q10 q19 true q13 true (Tropic.Pack.spot (Nat.pow 45 7)) (@Tropic.spot_intro _ _ 7 _ 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
        (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 45 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10))
        (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 45 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.spot (Nat.pow 45 12))))
        (Tropic.Lin.plus _ _ _ _ _ q136 _ q162) 0 (@Tropic.checked q10 q19 _ 45 rfl rfl) q182 :)
   exact Classical.byContradiction q184)

end OAI.NumberTheory.RankCircuits.Arena.Joint
