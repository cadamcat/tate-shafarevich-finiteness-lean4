-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaAV.Line.ShiftMetric
import Mathlib.NumberTheory.SumFourSquares

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits.EC

namespace SAV.SeedSmall

structure Shape (n : ℕ) where
  d : Fin 4 → ℕ
  eqn : n^2 = 2 + ∑ j, (d j)^2

lemma Shape.exists {n : ℕ} (h : 2 ≤ n) : Nonempty (Shape n) := by
  obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares (n^2 - 2)
  refine ⟨⟨![a,b,c,d], ?_⟩⟩
  rw [Fin.sum_univ_four]
  change n^2 = 2 + (a^2+b^2+c^2+d^2)
  rw [e, Nat.add_sub_of_le (show 2 ≤ n^2 by nlinarith)]

namespace Shape
open ShiftAlgebra

variable {n : ℕ} (S : Shape n)

def m : Fin 6 → ℕ := Fin.cons 1 (Fin.cons 1 S.d)

lemma m_le (hn : 2 ≤ n) (j : Fin 6) : S.m j ≤ n := by
  refine Fin.cases (show 1 ≤ n by omega) (fun j => ?_) j
  refine Fin.cases (show 1 ≤ n by omega) (fun j => ?_) j
  simp only [m, Fin.cons_succ]
  have h : (S.d j)^2 ≤ ∑ j, (S.d j)^2 :=
    Finset.single_le_sum (f := fun j => (S.d j)^2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  nlinarith [S.eqn]

def t (n : ℕ) : Fin 6 → ℕ := Fin.cons 0 (Fin.cons n 0)

variable {A : Type*} [AddCommGroup A]

def factor (x y : A) (j : Fin 6) : A := S.m j • x - t n j • y

lemma ratio_mixed {G : Type*} [CommGroup G] (H : A → G) (x y : A) :
    ratio n (H x) (H y) (H (x+y)) (H (x - n • y)) /
      ratio n (H y) (H x) (H (y+x)) (H (y - n • x)) /
      (H y ^ (n^2) / H (n • y)) *
      ∏ j, H x ^ ((S.d j)^2) / H (S.d j • x) =
    (H (y - n • x) * H (n • y)) / (H y * ∏ j, H (S.factor x y j)) := by
  rw [add_comm y x, mixed n S.d S.eqn]
  rw [Fin.prod_univ_succ (n := 5), Fin.prod_univ_succ (n := 4)]
  simp [factor, m, t]

variable {X : AV}

/-- Mixed scalar. -/
def frame (x y : X) : ℂ :=
  X.shift n x y / X.shift n y x / X.normer n y * ∏ j, X.normer (S.d j) x

/-- One of the mixed sections (up to a constant scaling). -/
def raw (i : Fin 6 → X.ι) (x y : X) : ℂ :=
  S.frame x y * ∏ j, X.coord (S.factor x y j) (i j)

variable [X.Standard]

lemma raw_act {g : AutC} (hg : X.Stable g) (i : Fin 6 → X.ι) (x y : X) :
    S.raw i (X.act g x) (X.act g y) = g (S.raw i x y) := by
  simp only [raw, frame, factor, ←hg.act_nsmul, ←hg.act_sub, hg.coord_act,
    hg.shift_act, hg.normer_act, map_mul, map_div₀, map_prod]

variable [X.Algebraic] [MetricKit]

lemma frame_norm (w : World) (x y : X) :
    w.v (S.frame x y) =
      X.weight w y * (∏ j, X.weight w (S.factor x y j)) /
        (X.weight w (y - n • x) * X.weight w (n • y)) := by
  simp only [frame, map_mul, map_div₀, map_prod, AV.shift_norm, AV.normer_norm]
  simp only [←Units.coe_prod, ←Units.val_mul, ←Units.val_div_eq_div_val, ratio_mixed]
  simp only [Units.coe_prod, Units.val_mul, Units.val_div_eq_div_val, AV.inverseWeight_val,
    Finset.prod_inv_distrib, ←mul_inv, inv_div_inv]

lemma raw_norm (w : World) (i : Fin 6 → X.ι) (x y : X) :
    w.v (S.raw i x y) * X.weight w (y - n • x) =
      X.weight w y / X.weight w (n • y) *
      ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j))) := by
  rw [raw, map_mul, frame_norm, map_prod, Finset.prod_mul_distrib]
  have hv := (X.weight_pos w (y - n • x)).ne'
  field_simp

lemma raw_upper (w : World) (i : Fin 6 → X.ι) (x y : X) :
    X.size w y / X.size w (n • y) * w.v (S.raw i x y) * X.weight w (y - n • x) ≤
      X.slack w ^ 8 := by
  have hp : ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j)))
      ≤ X.slack w ^ 6 := by
    simpa using (Finset.prod_le_prod (s := Finset.univ) (fun j _ => by (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 qi2 qi3 _
                                                                        let q2 := AV.weight X w (factor S x y j)
                                                                        let q3 := DFunLike.coe (World.v w) (X.coord (factor S x y j) (i j))
                                                                        have q5 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit
                                                                          (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q2
                                                                        have q8 := fun (q4 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q2) =>
                                                                          have q6 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q4 :);
                                                                          (@Iff.mp (0 < q2) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) q5 (@AV.weight_pos qi3 _ qi1 qi2 w
                                                                             (factor S x y j)) q6 :)
                                                                        have q9 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ q3
                                                                          (OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q2 q3) rfl _ false (Classical.byContradiction q8) (@And.left _ _
                                                                          (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _))
                                                                        exact Classical.byContradiction (fun (q1 : ¬0 ≤ q2 * q3) => q1 q9)))
      (fun j _ => X.weight_coord_le w (S.factor x y j) (i j)))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := PV.size X.toPV w y
   let q3 := PV.size X.toPV w (n • y)
   let q4 := DFunLike.coe (World.v w) (raw S i x y)
   let q5 := AV.weight X w (y - n • x)
   let q6 := (AV.slack X).toFun w
   let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3
   let q8 := Real.log q7
   let q9 := Real.log q2
   let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 q8
   let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
   let q12 := Real.log q11
   let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q12
   let q14 := Real.log q4
   let q15 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q12 q14
   let q16 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q11 q4
   let q17 := Real.log q16
   let q18 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q15 q17
   let q19 := Real.log q5
   let q20 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q17 q19
   let q21 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q16 q5
   let q22 := Real.log q21
   let q23 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q20 q22
   let q24 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit q6 8
   let q25 := Real.log q24
   let q26 := Real.log q6
   let q27 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q22 q25
   let q28 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q14 q19
   let q29 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q4 q5
   let q30 := Real.log q29
   let q31 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q28 q30
   let q32 := AV.weight X w (n • y)
   let q33 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q32
   let q34 := AV.weight X w y
   let q35 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q34) (Real.log q33)
   let q36 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q34 q32
   let q37 := Real.log q36
   let q38 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q35 q37
   let q39 := ∏ j, AV.weight X w (factor S x y j) * DFunLike.coe (World.v w) (X.coord (factor S x y j) (i j))
   let q40 := Real.log q39
   let q41 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q37 q40
   let q42 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q36 q39
   let q43 := Real.log q42
   let q44 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q41 q43
   let q45 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit q6 6
   let q46 := Real.log q45
   let q47 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q34) q9
   let q48 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q34 q2
   let q49 := Real.log q48
   let q50 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q47 q49
   let q51 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q6
   let q52 := Real.log q51
   let q53 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q32) (Real.log q3)
   let q54 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q32 q3
   let q55 := Real.log q54
   let q56 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q53 q55
   let q57 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 101) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 20)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => q8) fun (h : Nat) =>
     Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun (h : Nat) => q9) fun (h : Nat) => q10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (fun (h : Nat) => q13) fun (h : Nat) => q12) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7)
     (fun (h : Nat) => q14) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => q15) fun (h : Nat) => q18))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) => q17) fun (h : Nat) => q19) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12)
     (fun (h : Nat) => q20) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13) (fun (h : Nat) => q23) fun (h : Nat) => q22)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 17) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (fun (h : Nat) => q25)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 16) (fun (h : Nat) => q26) fun (h : Nat) => q27)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 18)
     (fun (h : Nat) => q28) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 19) (fun (h : Nat) => q31) fun (h : Nat) => q30)))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 30) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 25)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 22) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 21) (fun (h : Nat) => Real.log q33) fun
     (h : Nat) => Real.log q32) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 23) (fun (h : Nat) => Real.log q34) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 24) (fun (h : Nat) => q35) fun (h : Nat) => q38))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 27)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 26) (fun (h : Nat) => q37) fun (h : Nat) => q40) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 28)
     (fun (h : Nat) => q41) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 29) (fun (h : Nat) => q44) fun (h : Nat) => q43))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 35) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 32)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 31) (fun (h : Nat) => q46) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q40 q46)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 33) (fun (h : Nat) => q47) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 34) (fun (h : Nat) => q50)
     fun (h : Nat) => q49))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 38) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 36) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q49 q26) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 37) (fun (h : Nat) => q52) fun (h : Nat) => q53))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 39) (fun (h : Nat) => q56) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 40) (fun (h : Nat) => q55)
     fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q52 q55))))))
   have q58 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 3 q9 101 rfl rfl
   have q59 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 0 q8 101 rfl rfl
   have q60 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 4 q10 101 rfl rfl
   have q61 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q60 (@Eq.refl ℝ q10)
   have q62 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 5 q13 101 rfl rfl
   have q63 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 6 q12 101 rfl rfl
   have q64 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q10 q12
   have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q57 q13 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 5)) q62 q12 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 6)) q63 q10 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 4)) q60 q64
   have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 4)))) q65
   have q67 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q61 _ q66
   have q68 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 101 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 101 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 101 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q3))) _ q67
   have q69 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 7 q14 101 rfl rfl
   have q70 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 8 q15 101 rfl rfl
   have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q63 _ _ q69 _ _ q70 rfl
   have q72 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 10 q17 101 rfl rfl
   have q73 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 11 q19 101 rfl rfl
   have q74 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 12 q20 101 rfl rfl
   have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q72 _ _ q73 _ _ q74 rfl
   have q76 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 9 q18 101 rfl rfl
   have q77 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q15 q17
   have q78 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q57 q18 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 9)) q76 q17 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 10)) q72 q15 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 8)) q70 q77
   have q79 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 8)))) q78
   have q80 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q79 _ q75
   have q81 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q71 _ q80
   have q82 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q68 _ q81
   have q83 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 15 q25 101 rfl rfl
   have q84 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 16 q26 101 rfl rfl
   have q85 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q6 8
   have q86 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale OAI.NumberTheory.RankCircuits.Mist.kit q57 q25 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 15)) q83 q26 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 16)) q84 1 8 q85
   have q87 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 17 q27 101 rfl rfl
   have q88 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 14 q22 101 rfl rfl
   have q89 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q22 q25
   have q90 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q87 _ _ q83 _ _ q88 q89
   have q91 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 17)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 14)))) q90
   have q92 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q86 _ q91
   have q93 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 13 q23 101 rfl rfl
   have q94 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q20 q22
   have q95 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q57 q23 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 13)) q93 q22 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 14)) q88 q20 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 12)) q74 q94
   have q96 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 12)))) q95
   have q97 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q96 _ q92
   have q98 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 19 q31 101 rfl rfl
   have q99 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 20 q30 101 rfl rfl
   have q100 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 18 q28 101 rfl rfl
   have q101 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q28 q30
   have q102 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q98 _ _ q99 _ _ q100 q101
   have q103 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q69 _ _ q73 _ _ q100 (@Eq.refl ℝ q28)
   have q104 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 18)))) q103
   have q105 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q104 _ q102
   have q106 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 22 (Real.log q32) 101 rfl rfl
   have q107 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 2 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 101 rfl rfl
   have q108 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q32
   have q109 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 21 (Real.log q33) 101 rfl rfl
   have q110 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q109 _ _ q106 _ _ q107 q108
   have q111 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q110
   have q112 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 23 (Real.log q34) 101 rfl rfl
   have q113 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 24 q35 101 rfl rfl
   have q114 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q112 _ _ q109 _ _ q113 rfl
   have q115 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q111 _ q114
   have q116 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q105 _ q115
   have q117 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q97 _ q116
   have q118 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q82 _ q117
   have q119 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 26 q37 101 rfl rfl
   have q120 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 27 q40 101 rfl rfl
   have q121 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 28 q41 101 rfl rfl
   have q122 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q119 _ _ q120 _ _ q121 (@Eq.refl ℝ q41)
   have q123 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 29 q44 101 rfl rfl
   have q124 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 30 q43 101 rfl rfl
   have q125 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q41 q43
   have q126 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q123 _ _ q124 _ _ q121 q125
   have q127 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q126
   have q128 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q122 _ q127
   have q129 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 25 q38 101 rfl rfl
   have q130 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q35 q37
   have q131 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q57 q38 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 25)) q129 q37 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 26)) q119 q35 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 24)) q113 q130
   have q132 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 25)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 26))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 24)))) q131
   have q133 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q132 _ q128
   have q134 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (@raw_norm n S _ qi1 qi2 qi3 w i x y)
   have q135 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req OAI.NumberTheory.RankCircuits.Mist.kit q57 q30 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 20)) q99 q43 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 30)) q124 q134
   have q136 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 20))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 30)))) q135
   have q137 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 31 q46 101 rfl rfl
   have q138 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q6 6
   have q139 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q137 _ _ q84 _ _ q138
   have q140 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q139
   have q141 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q40 q46
   have q142 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 32 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q40 q46) 101 rfl rfl
   have q143 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q142 _ _ q137 _ _ q120 q141
   have q144 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q140 _ q143
   have q145 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q136 _ q144
   have q146 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q133 _ q145
   have q147 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 33 q47 101 rfl rfl
   have q148 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q112 _ _ q58 _ _ q147 rfl
   have q149 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q148
   have q150 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 34 q50 101 rfl rfl
   have q151 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 35 q49 101 rfl rfl
   have q152 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q47 q49
   have q153 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q57 q50 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 34)) q150 q49 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 35)) q151 q47 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 33)) q147 q152
   have q154 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q49 q26
   have q155 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 36 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q49 q26) 101 rfl rfl
   have q156 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q155 _ _ q84 _ _ q151 q154
   have q157 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q153 _ q156
   have q158 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q149 _ q157
   have q159 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 39 q56 101 rfl rfl
   have q160 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 40 q55 101 rfl rfl
   have q161 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 38 q53 101 rfl rfl
   have q162 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q53 q55
   have q163 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q57 q56 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 39)) q159 q55 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 40)) q160 q53 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 38)) q161 q162
   have q164 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 39)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 40))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 38)))) q163
   have q165 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 37 q52 101 rfl rfl
   have q166 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q52 q55
   have q167 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q57 41 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q52 q55) 101 rfl rfl
   have q168 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q167 _ _ q160 _ _ q165 q166
   have q169 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q164 _ q168
   have q170 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q57 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q57 q52 _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q57 37 q52 101 rfl rfl) q26 _ q84 _ _ q107 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q6)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q57 _ _ q106 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q57 1 _ 101 rfl rfl) q53 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q57 38 q53 101 rfl rfl) rfl)) _ q169
   have q171 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q158 _ q170
   have q172 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q146 _ q171
   have q173 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q118 _ q172
   have q174 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q27 _ q173
   have q175 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
   have q176 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q175
   have q177 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q107 q176
   have q178 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
   let q181 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q21 q24
   have q182 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q21 q24
   have q185 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit q6 q24 4 rfl
   have q187 := @OAI.NumberTheory.RankCircuits.Mist.Abs.basic ℂ Complex.instField (World.v w) (raw S i x y)
   have q190 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q5
   have q193 := fun (q189 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q5) => have q191 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q189 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q190 (@AV.weight_pos qi3 _ qi1 qi2 w (y - n • x)) q191 :)
   have q221 := fun (q218 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q5) =>
     have q219 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q218 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q190 (@AV.weight_pos qi3 _ qi1 qi2 w (y - n • x)) q219 :)
   have q233 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q34 q32
   have q235 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q34
   have q238 := fun (q234 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q34) =>
     have q236 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q34 true q234 :);
     (@Iff.mp (0 < q34) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q34) q235 (@AV.weight_pos qi3 _ qi1 qi2 w y) q236 :)
   have q240 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q32
   have q241 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q32 q33 rfl true true
   have q244 := fun (q239 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q33) =>
     have q242 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q33 true q239 :);
     (@Iff.mp (0 < q32) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q32) q240 (@AV.weight_pos qi3 _ qi1 qi2 w (n • y)) (Iff.mp q241 q242) :)
   have q245 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q34 q33 q36 q233 q238 q244
   have q246 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q233 q245
   have q247 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q38 false q246
   have q248 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q129 q247
   have q250 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q4 q5 q29 (@Eq.refl ℝ q29) false false (And.left q187) (Classical.byContradiction q193)
   have q251 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (@raw_norm n S _ qi1 qi2 qi3 w i x y)
   have q255 := fun (q252 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q34) => have q253 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q252 :);
     (@Iff.mp (0 < q34) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q34) q235 (@AV.weight_pos qi3 _ qi1 qi2 w y) q253 :)
   have q259 := fun (q256 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q33) => have q257 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q256 :);
     (@Iff.mp (0 < q32) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q32) q240 (@AV.weight_pos qi3 _ qi1 qi2 w (n • y)) (Iff.mp q241 q257) :)
   have q260 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q36 q233 _ _ (Classical.byContradiction q255) (Classical.byContradiction q259)
   have q277 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q39 q45
   have q278 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q39 q45)) q277 hp
   have q297 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q2
   have q298 := @Iff.mp (1 ≤ q2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q2)) q297 (PV.one_le_size X.toPV w y)
   have q301 := fun (q295 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q2) => have q296 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q295 :);
     have q299 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q2 true q298 q296 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q299 :)
   have q302 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q48 rfl _ _ (Classical.byContradiction q255) (Classical.byContradiction q301)
   have q306 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q48 q6
   have q307 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q48 q6)) q306
     (@AV.weight_upper qi3 _ qi1 qi2 w y)
   have q312 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q32 q33 rfl false false
   have q315 := fun (q311 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q32) => have q313 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q33 true
     (Iff.mpr q312 q311) :); (@Iff.mp (0 < q32) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q32) q240 (@AV.weight_pos qi3 _ qi1 qi2 w (n • y)) (Iff.mp q241 q313) :)
   have q317 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q3 q7 rfl false false
   have q329 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit q6 q45 5 rfl
   have q330 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q6 q51 rfl false false
   have q331 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q6 q51 rfl true false
   have q334 := fun (q332 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q6) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q48 q6 true q307 q332 q302
   have q344 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q51 q54
   have q345 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q51 q54)) q344
     (@AV.weight_lower qi3 _ qi1 qi2 w (n • y))
   have q353 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit q6 q24 7 rfl
   have q366 := fun (q1 : (¬q2 / q3 * q4 * q5 ≤ q6 ^ 8 :)) => have q184 := (fun (q180 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q181) => have q183 := (@Iff.mpr _
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q181) q182 q180 :); (q1 q183 :) :); have q196 := (fun
     (q179 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q11) => have q186 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q179 :);
     have q188 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q16) _ false q186 (And.left q187) :); have q194 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q188
     (Classical.byContradiction q193) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q21 q24 false q184 q185 q194 :) :); have q197 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q178 q196 :);
     have q198 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 false q197 :); have q199 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q62 q198 :);
     have q200 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q57 true q27 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 2))) q177
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 5)) q199 :); have q201 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q174 _ q200 :); have q208 := (fun
     (q203 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q11) => have q204 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q203 :);
     have q205 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q11 q4 q16 (@Eq.refl ℝ q16) true false q204 (And.left q187) :);
     have q206 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q205 (Classical.byContradiction q193) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q21 q24 false q184 q185 q206 :) :); have q213 := (fun
     (q202 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) => have q209 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q202 :);
     have q210 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q208) q209 :); have q211 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q210
     (Classical.byContradiction q193) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q21 q24 false q184 q185 q211 :) :);
     have q214 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q11 q4 q16 (@Eq.refl ℝ q16) q196 q213 :); have q215 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q214 :);
     have q216 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q18 false q215 :); have q217 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q76 q216 :);
     have q222 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q16 q5 q21 (@Eq.refl ℝ q21) q214 q221 :); have q223 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q222 :);
     have q224 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q23 false q223 :); have q225 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q93 q224 :);
     have q226 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 q5 q29 rfl q213 q221 :); have q227 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q226 :);
     have q228 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q31 true q227 :);
     have q229 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q57 true q27 true q31 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 19)) q98 q228 :);
     have q230 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 13)) q225 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 19))) q229 :); have q231 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 9)) q217 _ q230 :);
     have q232 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q201 _ q231 :); have q266 := (fun (q249 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q39) =>
     have q261 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q39 true q249 :); have q262 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q260 q261 :);
     have q263 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q29) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q42) q251 q262 :);
     have q264 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q250 q263 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 q5 q29 rfl q213 q221 q264 :) :);
     have q267 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q36 q39 q42 (@Eq.refl ℝ q42) q245 q266 :); have q268 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q267 :);
     have q269 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q44 false q268 :);
     have q270 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q57 true q27 false q44 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 29)) q123 q269 :); have q276 := (fun
     (q271 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q39) => have q272 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q260 q271 :); have q273 := (@Iff.mpr
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q29) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q42) q251 q272 :);
     have q274 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q250 q273 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 q5 q29 rfl q213 q221 q274 :) :);
     have q279 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q39 q45 false q278 q276 :); have q280 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q27 true _ _ q142 q279 :);
     have q281 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 29)) q270 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 32))) q280 :); have q282 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 25)) q248 _ q281 :); have q289 := (fun
     (q283 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q2) =>
     have q284 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q2 q7 q11 q178 q283 :);
     have q285 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q284 :); have q286 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q285 (And.left q187) :);
     have q287 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q286 (Classical.byContradiction q193) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q21 q24 false q184 q185 q287 :) :);
     have q290 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q34 q2 q48 rfl q238 q289 :); have q291 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q290 :);
     have q292 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q50 true q291 :); have q293 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q150 q292 :); have q305 := (fun
     (q294 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q48) => have q303 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q302 q294 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q34 q2 q48 rfl q238 q289 q303 :) :); have q308 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q48 q6 false q307 q305 :);
     have q309 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q27 true _ _ q155 q308 :); have q310 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 34))) q293 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 36))) q309 :); have q323 := (fun
     (q316 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) => have q318 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q7 q11 q178
     (Iff.mpr q317 q316) :); have q319 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q318 :); have q320 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q319
     (And.left q187) :); have q321 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q320 (Classical.byContradiction q193) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q21 q24 false q184 q185 q321 :) :);
     have q324 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q32 q3 q54 rfl q315 q323 :); have q325 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q324 :);
     have q326 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q56 false q325 :); have q327 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q159 q326 :); have q343 := (fun
     (q328 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q51) => have q335 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q331 (Classical.byContradiction q334)) q328 :);
     have q336 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q45) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) q329
     (Iff.mp q330 q335) :); have q337 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q45 true q336 :); have q338 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q39 q45 true q278 q337 :);
     have q339 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false true q260 q338 :); have q340 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q29)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q42) q251 q339 :); have q341 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q250 q340 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 q5 q29 rfl q213 q221 q341 :) :); have q346 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q51 q54 false q345 q343 :);
     have q347 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q27 true _ _ q167 q346 :); have q348 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 101 39)) q327 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 41))) q347 :); have q349 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q310 _ q348 :);
     have q350 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q282 _ q349 :); have q351 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q232 _ q350 :); have q363 := (fun
     (q352 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q24) => have q354 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q185 q352 :); have q355 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q24) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) q353 q354 :); have q356 := (@Iff.mpr
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q45) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) q329 q355 :);
     have q357 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q45 true q356 :); have q358 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q39 q45 true q278 q357 :);
     have q359 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false true q260 q358 :); have q360 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q29)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q42) q251 q359 :); have q361 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q250 q360 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 q5 q29 rfl q213 q221 q361 :) :); have q364 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q21 q24 false q184 q363 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q57 true q27 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 17))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 17 _ 101 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 0))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 0)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 4)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 4))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 101 8)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 101 8))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 101 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 12))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 101 12))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 101 15)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 16)) 8)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 17))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 14)))))))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 18))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 19))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 18))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 21))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 22))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 21))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 24)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 25))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 26))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 24))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 26)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 27)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 28)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 29)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 30))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 28))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 20)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 30))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 31)) 1)
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 16)) 6)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 32)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 31))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 27))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 3)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 33))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 34)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 35))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 33)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 36))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 35)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 37))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 22)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 38))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 39)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 40))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 38))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 41))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 40))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 37)))))))))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 5))))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 13))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 19)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 25)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 29)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 32))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 34))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 36)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 39)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 101 41))))))) q351 0
        (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q57 _ 101 rfl rfl) q364 :)
   exact Classical.byContradiction q366)

lemma raw_lower (w : World) (x y : X) :
    ∃ i, (X.slack w ^ 8)⁻¹ ≤
      X.size w y / X.size w (n • y) * w.v (S.raw i x y) * X.weight w (y - n • x) := by
  choose i hi using fun j => X.exists_peak w (S.factor x y j)
  have hp : ((X.slack w)⁻¹) ^ 6 ≤
      ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j))) := by
    simp_rw [(hi _).eq]
    simpa using (Finset.prod_le_prod (s := Finset.univ) (fun j _ => by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q3 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit ((AV.slack X).toFun w)
                                                                          (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit ((AV.slack X).toFun w)) rfl true false
                                                                        have q8 := fun (q1 : ¬0 ≤ ((AV.slack X).toFun w)⁻¹) => have q4 := (fun (q2 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false
                                                                          ((AV.slack X).toFun w)) => q1 (Iff.mpr q3 q2) :); have q5 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np
                                                                          (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) ((AV.slack X).toFun w) true (@Iff.mp _ _
                                                                          (@OAI.NumberTheory.RankCircuits.Tropic.Op.leSub _ _ _) (@Slack.one_le _ w)) q4 :);
                                                                          have q6 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover OAI.NumberTheory.RankCircuits.Mist.kit
                                                                          (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q5 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q6 :)
                                                                        exact Classical.byContradiction q8))
      (fun j _ => X.weight_lower w (S.factor x y j)))
  refine ⟨i, ?_⟩
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := (AV.slack X).toFun w
   let q3 := PV.size X.toPV w y
   let q4 := PV.size X.toPV w (n • y)
   let q5 := DFunLike.coe (World.v w) (raw S i x y)
   let q6 := AV.weight X w (y - n • x)
   let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit q2 8
   have q8 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q7
   let q9 := Real.log q2
   let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q7
   let q11 := Real.log q10
   let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4
   let q13 := Real.log q3
   let q14 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q13 (Real.log q12)
   let q15 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q3 q4
   let q16 := Real.log q15
   let q17 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q14 q16
   let q18 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q16 (Real.log q5)
   let q19 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q15 q5
   let q20 := Real.log q19
   let q21 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q18 q20
   let q22 := Real.log q6
   let q23 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q20 q22
   let q24 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q19 q6
   let q25 := Real.log q24
   let q26 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q23 q25
   let q27 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q11 q25
   let q28 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q5 q6
   let q29 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) q22) (Real.log q28)
   let q30 := AV.weight X w (n • y)
   let q31 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q30
   let q32 := AV.weight X w y
   let q33 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q32) (Real.log q31)
   let q34 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q32 q30
   let q35 := Real.log q34
   let q36 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q33 q35
   let q37 := ∏ j, AV.weight X w (factor S x y j) * DFunLike.coe (World.v w) (X.coord (factor S x y j) (i j))
   let q38 := Real.log q37
   let q39 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q35 q38
   let q40 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q34 q37
   let q41 := Real.log q40
   let q42 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q39 q41
   let q43 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q2
   let q44 := Real.log q43
   let q45 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit q43 6
   let q46 := Real.log q45
   let q47 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q32) q13
   let q48 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q32 q3
   let q49 := Real.log q48
   let q50 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q47 q49
   let q51 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q30) (Real.log q4)
   let q52 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q30 q4
   let q53 := Real.log q52
   let q54 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q51 q53
   let q55 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 129) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 20)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => Real.log q7) fun (h : Nat) =>
     q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) => q11) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun (h : Nat) => Real.log q12))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (fun (h : Nat) => Real.log q4) fun (h : Nat) => q13) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 7) (fun (h : Nat) => q14) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => q17) fun (h : Nat) => q16))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) => Real.log q5) fun (h : Nat) => q18) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 12) (fun (h : Nat) => q21) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13) (fun (h : Nat) => q20) fun (h : Nat) => q22)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 17) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (fun (h : Nat) => q23)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 16) (fun (h : Nat) => q26) fun (h : Nat) => q25)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 18)
     (fun (h : Nat) => q27) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 19) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
     (Real.log q5) q22) fun (h : Nat) => q29))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 31) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 25)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 22) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 21) (fun (h : Nat) => Real.log q28) fun
     (h : Nat) => Real.log q31) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 23) (fun (h : Nat) => Real.log q30) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 24) (fun (h : Nat) => Real.log q32) fun (h : Nat) => q33))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 28)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 26) (fun (h : Nat) => q36) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 27) (fun (h : Nat) => q35)
     fun (h : Nat) => q38)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 29) (fun (h : Nat) => q39) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 30)
     (fun (h : Nat) => q42) fun (h : Nat) => q41)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 36) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 33) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 32) (fun (h : Nat) => q44) fun (h : Nat) => q46) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 34) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q46 q38) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 35) (fun (h : Nat) =>
     q47) fun (h : Nat) => q50))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 39) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 37) (fun
     (h : Nat) => q49) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 38) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q44 q49) fun
     (h : Nat) => q51)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 40) (fun (h : Nat) => q54) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 41)
     (fun (h : Nat) => q53) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q53 q9))))))
   have q56 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 2 q11 129 rfl rfl
   have q57 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 0 (Real.log q7) 129 rfl rfl
   have q58 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 3 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 129 rfl rfl
   have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q56 _ _ q57 _ _ q58 q8
   have q60 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q59
   have q61 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 5 (Real.log q4) 129 rfl rfl
   have q62 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q4
   have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 4 _ 129 rfl rfl) _ _ q61 _ _ q58 q62
   have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q60 _ q63
   have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 129 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 129 rfl rfl) 1 8 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q2 8)) _ q64
   have q66 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 8 q17 129 rfl rfl
   have q67 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 9 q16 129 rfl rfl
   have q68 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 7 q14 129 rfl rfl
   have q69 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q14 q16
   have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q55 q17 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 8)) q66 q16 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 9)) q67 q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 7)) q68 q69
   have q71 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 10 (Real.log q5) 129 rfl rfl
   have q72 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 11 q18 129 rfl rfl
   have q73 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q67 _ _ q71 _ _ q72 rfl
   have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q55 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 11)))) q73
   have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q70 _ q74
   have q76 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q55 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q55 q13 _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 6 q13 129 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 4 _ 129 rfl rfl) q14 _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 7 q14 129 rfl rfl) rfl)) _ q75
   have q77 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q65 _ q76
   have q78 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 12 q21 129 rfl rfl
   have q79 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 13 q20 129 rfl rfl
   have q80 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q18 q20
   have q81 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q55 q21 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12)) q78 q20 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 13)) q79 q18 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 11)) q72 q80
   have q82 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 16 q26 129 rfl rfl
   have q83 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 17 q25 129 rfl rfl
   have q84 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 15 q23 129 rfl rfl
   have q85 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q23 q25
   have q86 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q55 q26 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 16)) q82 q25 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 17)) q83 q23 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 15)) q84 q85
   have q87 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 14 q22 129 rfl rfl
   have q88 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q79 _ _ q87 _ _ q84 (@Eq.refl ℝ q23)
   have q89 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q55 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 15)))) q88
   have q90 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q89 _ q86
   have q91 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus OAI.NumberTheory.RankCircuits.Mist.kit q55 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 11)))) q81 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 15))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 15))))) q90
   have q92 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 18 q27 129 rfl rfl
   have q93 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q11 q25
   have q94 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q55 q27 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 18)) q92 q25 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 17)) q83 q11 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2)) q56 q93
   have q95 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q55 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 18)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 2)))) q94
   have q96 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q71 _ _ q87 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 19 _ 129 rfl rfl) rfl
   have q97 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q95 _ q96
   have q98 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q55 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q55 q29 _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 20 q29 129 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 21 _ 129 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 19 _ 129 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q55 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 22 _ 129 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 23 _ 129 rfl rfl) _ _ q58 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q30))
   have q99 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q97 _ q98
   have q100 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q91 _ q99
   have q101 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q77 _ q100
   have q102 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 26 q36 129 rfl rfl
   have q103 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 27 q35 129 rfl rfl
   have q104 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 25 q33 129 rfl rfl
   have q105 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q33 q35
   have q106 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q55 q36 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 26)) q102 q35 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 27)) q103 q33 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 25)) q104 q105
   have q107 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 28 q38 129 rfl rfl
   have q108 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 29 q39 129 rfl rfl
   have q109 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q103 _ _ q107 _ _ q108 rfl
   have q110 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q109
   have q111 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q106 _ q110
   have q112 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q55 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q55 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 24 _ 129 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 22 _ 129 rfl rfl) q33 _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 25 q33 129 rfl rfl) rfl)) _ q111
   have q113 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 30 q42 129 rfl rfl
   have q114 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 31 q41 129 rfl rfl
   have q115 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q39 q41
   have q116 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q55 q42 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 30)) q113 q41 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 31)) q114 q39 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 29)) q108 q115
   have q117 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (@raw_norm n S _ qi1 qi2 qi3 w i x y)
   have q118 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 21 _ 129 rfl rfl) _ _ q114 q117
   have q119 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q116 _ q118
   have q120 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 33 q46 129 rfl rfl
   have q121 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 32 q44 129 rfl rfl
   have q122 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q43 6
   have q123 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q120 _ _ q121 _ _ q122
   have q124 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q55 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q55 q44 _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 32 q44 129 rfl rfl) q9 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q55 1 q9 129 rfl rfl) _ _ q58 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q2)) 7) _ q123
   have q125 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q119 _ q124
   have q126 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q112 _ q125
   have q127 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 24 (Real.log q32) 129 rfl rfl
   have q128 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 6 q13 129 rfl rfl
   have q129 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 35 q47 129 rfl rfl
   have q130 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q127 _ _ q128 _ _ q129 (@Eq.refl ℝ q47)
   have q131 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 36 q50 129 rfl rfl
   have q132 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 37 q49 129 rfl rfl
   have q133 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q47 q49
   have q134 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q131 _ _ q132 _ _ q129 q133
   have q135 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q134
   have q136 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q130 _ q135
   have q137 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q46 q38
   have q138 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 34 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q46 q38) 129 rfl rfl
   have q139 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q138 _ _ q107 _ _ q120 q137
   have q140 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q139 _ q136
   have q141 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q44 q49
   have q142 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 38 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q44 q49) 129 rfl rfl
   have q143 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q142 _ _ q132 _ _ q121 q141
   have q144 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 23 (Real.log q30) 129 rfl rfl
   have q145 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 39 q51 129 rfl rfl
   have q146 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q144 _ _ q61 _ _ q145 (@Eq.refl ℝ q51)
   have q147 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q55 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 39)))) q146
   have q148 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q143 _ q147
   have q149 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 40 q54 129 rfl rfl
   have q150 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 41 q53 129 rfl rfl
   have q151 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q51 q53
   have q152 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q149 _ _ q150 _ _ q145 q151
   have q153 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 1 q9 129 rfl rfl
   have q154 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q53 q9
   have q155 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 42 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q53 q9) 129 rfl rfl
   have q156 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q155 _ _ q153 _ _ q150 q154
   have q157 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q152 _ q156
   have q158 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q148 _ q157
   have q159 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q140 _ q158
   have q160 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q126 _ q159
   have q161 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q101 _ q160
   have q162 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q27 _ q161
   have q163 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
   have q164 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q163
   have q165 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q58 q164
   have q166 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times OAI.NumberTheory.RankCircuits.Mist.kit q55 true q27 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 3)) q165 8
   have q167 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q3 q4
   have q169 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q2 q43 rfl true true
   have q171 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q32
   have q174 := fun (q170 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q32) => have q172 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q170 :);
     (@Iff.mp (0 < q32) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q32) q171 (@AV.weight_pos qi3 _ qi1 qi2 w y) q172 :)
   have q177 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q43 q48
   have q178 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q43 q48)) q177
     (@AV.weight_lower qi3 _ qi1 qi2 w y)
   let q180 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
   have q181 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q180 q2
   have q182 := @Iff.mp (1 ≤ q2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q180 q2)) q181 (Slack.one_le
     (AV.slack X) w)
   have q185 := fun (q168 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) =>
     have q175 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 true q168 :); have q176 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q48 rfl _ _
     (Classical.byContradiction q174) q175 :); have q179 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q43 q48 true q178 q176 :); have q183 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q180 q2 true q182
     (Iff.mp q169 q179) :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q183 :)
   have q187 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q180 q4
   have q188 := @Iff.mp (1 ≤ q4) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q180 q4)) q187
     (PV.one_le_size X.toPV w (n • y))
   have q189 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q12 rfl true true
   have q193 := fun (q186 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12) =>
     have q190 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q186 :); have q191 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q180 q4 true q188 (Iff.mp q189 q190) :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q191 :)
   have q194 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q12 q15 q167 q185 q193
   have q195 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q167 q194
   have q196 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q17 true q195
   have q197 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q66 q196
   have q198 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q55 true q27 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 3)) 8) q166
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 8))) q197
   have q199 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q162 _ q198
   have q201 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q32 q30
   have q205 := fun (q202 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q32) =>
     have q203 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q32 true q202 :);
     (@Iff.mp (0 < q32) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q32) q171 (@AV.weight_pos qi3 _ qi1 qi2 w y) q203 :)
   have q207 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q30
   have q208 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q30 q31 rfl true true
   have q211 := fun (q206 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q31) =>
     have q209 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q31 true q206 :);
     (@Iff.mp (0 < q30) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q30) q207 (@AV.weight_pos qi3 _ qi1 qi2 w (n • y)) (Iff.mp q208 q209) :)
   have q212 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q32 q31 q34 q201 q205 q211
   have q214 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit q43 q45 5 (@Eq.refl ℝ q45)
   have q215 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit q43 q45 3 rfl
   have q217 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q45 q37
   have q218 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q45 q37)) q217 hp
   have q225 := fun (q213 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q37) =>
     have q216 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q37 true q213 :); have q219 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q45 q37 true q218 q216 :);
     have q220 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q215 q219 :); have q221 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q45)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q43) q214 q220 :); have q222 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q43 true q221 :);
     have q223 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q180 q2 true q182 (Iff.mp q169 q222) :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q223 :)
   have q226 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (@raw_norm n S _ qi1 qi2 qi3 w i x y)
   have q228 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q6
   have q231 := fun (q227 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q6) => have q229 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q227 :);
     (@Iff.mp (0 < q6) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) q228 (@AV.weight_pos qi3 _ qi1 qi2 w (y - n • x)) q229 :)
   have q232 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ q5 _ q28 rfl false _ (@And.left _ _ (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q231)
   have q233 := @Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q28) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q40) q226 q232
   have q234 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (@raw_norm n S _ qi1 qi2 qi3 w i x y)
   have q240 := fun (q200 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q5) =>
     have q235 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q200 :); have q236 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q28 rfl _ _ q235
     (Classical.byContradiction q231) :); have q237 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q28)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q40) q234 q236 :); have q238 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q233 q237 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q34 q37 q40 (@Eq.refl ℝ q40) q212 q225 q238 :)
   have q241 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q15 q5 q19 (@Eq.refl ℝ q19) q194 q240
   have q242 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q241
   have q243 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q21 true q242
   have q244 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q78 q243
   have q248 := fun (q245 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) =>
     have q246 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q245 :);
     (@Iff.mp (0 < q6) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) q228 (@AV.weight_pos qi3 _ qi1 qi2 w (y - n • x)) q246 :)
   have q249 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q19 q6 q24 (@Eq.refl ℝ q24) q241 q248
   have q250 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q249
   have q251 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q26 true q250
   have q252 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q27 _ _ _ q82 q251
   have q253 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q55 20 q29 129 rfl rfl
   have q254 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q5 q6 q28 rfl q240 q248
   have q255 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q254
   have q256 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q29 false q255
   have q257 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q55 true q27 false q29 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 20)) q253 q256
   have q258 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 16))) q252 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 20)) q257
   have q259 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12))) q244 _ q258
   have q260 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q199 _ q259
   have q261 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q201 q212
   have q262 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q36 true q261
   have q263 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q55 true q27 true q36 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 26)) q102 q262
   have q264 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q34 q37 q40 (@Eq.refl ℝ q40) q212 q225
   have q265 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q40) q264
   have q266 := @OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero.{0} OAI.NumberTheory.RankCircuits.Mist.kit q42 true q265
   have q267 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q55 true q27 true q42 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 30)) q113 q266
   have q274 := fun (q268 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q45) => have q269 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q215 q268 :); have q270 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q45) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q43) q214 q269 :);
     have q271 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q43 true q270 :); have q272 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q180 q2 true q182 (Iff.mp q169 q271) :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q272 :)
   have q275 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q45 q37 false q218 q274
   have q276 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q27 true _ _ q138 q275
   have q277 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 30))) q267 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 34))) q276
   have q278 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q55 true q27 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 26))) q263
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 30))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 34)))) q277
   have q279 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q32 q3 q48 rfl q205 q185
   have q280 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q279
   have q281 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q50 false q280
   have q282 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q55 true q27 false q50 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 36)) q131 q281
   have q286 := fun (q283 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q43) => have q284 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q180 q2 true q182 (@Iff.mp _ _ q169 q283) :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q284 :)
   have q287 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q43 q48 false q178 q286
   have q288 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q27 true _ _ q142 q287
   have q289 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 36)) q282 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 129 38))) q288
   have q291 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q30 q31 rfl false false
   have q294 := fun (q290 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q30) => have q292 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q31 true
     (Iff.mpr q291 q290) :); (@Iff.mp (0 < q30) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q30) q207 (@AV.weight_pos qi3 _ qi1 qi2 w (n • y)) (Iff.mp q208 q292) :)
   have q296 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q12 rfl false false
   have q300 := fun (q295 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) => have q297 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true
     (Iff.mpr q296 q295) :); have q298 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q180 q4 true q188 (Iff.mp q189 q297) :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q298 :)
   have q301 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q30 q4 q52 rfl q294 q300
   have q302 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q301
   have q303 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q54 true q302
   have q304 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q55 true q27 true q54 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 40)) q149 q303
   have q306 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q30 q31 rfl true false
   have q310 := fun (q307 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q31) => have q308 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q307 :);
     (@Iff.mp (0 < q30) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q30) q207 (@AV.weight_pos qi3 _ qi1 qi2 w (n • y)) (Iff.mp q208 q308) :)
   have q311 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q12 rfl true false
   have q316 := fun (q312 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q12) => have q313 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q312 :);
     have q314 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q180 q4 true q188 (Iff.mp q189 q313) :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q314 :)
   have q317 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q52 rfl _ _ (Iff.mp q306 (Classical.byContradiction q310)) (Iff.mp q311 (Classical.byContradiction q316))
   have q320 := fun (q305 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q52) => have q318 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q317 q305 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q30 q4 q52 rfl q294 q300 q318 :)
   have q321 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q52 q2
   have q322 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q52 q2)) q321
     (@AV.weight_upper qi3 _ qi1 qi2 w (n • y))
   have q323 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q52 q2 false q322 q320
   have q324 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q27 true _ _ q155 q323
   have q325 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 40))) q304 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 42))) q324
   have q326 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q289 _ q325
   have q327 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q278 _ q326
   have q328 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q260 _ q327
   let q330 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q24
   have q331 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q10 q24
   have q341 := fun (q335 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3) => have q336 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q335 :);
     have q337 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q32 q3 q48 (@Eq.refl ℝ q48) false true (Classical.byContradiction q174) q336 :);
     have q338 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q43 q48 true q178 q337 :); have q339 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q180 q2 true q182 (Iff.mp q169 q338) :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q339 :)
   have q342 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q15 q167 _ _ (Classical.byContradiction q341) (Classical.byContradiction q316)
   have q343 := @OAI.NumberTheory.RankCircuits.Mist.Abs.basic ℂ Complex.instField (World.v w) (raw S i x y)
   have q344 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q19) false false q342 (And.left q343)
   have q345 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q344 (Classical.byContradiction q231)
   have q348 := fun (q334 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q24) => have q346 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q345 q334 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q19 q6 q24 (@Eq.refl ℝ q24) q241 q248 q346 :)
   have q351 := fun (q1 : (¬(q2 ^ 8)⁻¹ ≤ q3 / q4 * q5 * q6 :)) => have q333 := (fun (q329 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q330) => have q332 := (@Iff.mpr _
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q330) q331 q329 :); (q1 q332 :) :); have q349 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q10 q24 false q333 q348 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q55 true q27 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 18))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 18 _ 129 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 1)) 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 0)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 129 3)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 129 7))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 8))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 7)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 10)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 11)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 13)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 11)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 14)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 15))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 129 15)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 18)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 10))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 19))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 20))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 21))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 19))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 22)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 23))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 3)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 24))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 22))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 25))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 26)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 27)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 25)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 27)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 28))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 29))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 30)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 31))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 29)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 21)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 31))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 32)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 3)))) 7) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 129 33)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 32)) 6))))))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 34)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 28))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 129 33)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 24))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 35)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 36)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 37)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 35))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 38)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 37)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 32)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 39)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 40)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 41))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 129 39)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 42)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 129 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 41))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 3)) 8) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 8)))))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 20))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 26))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 30))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 34)))))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 36)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 38)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 40)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 129 42))))))) q328 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q55 _ 129 rfl rfl) q349 :)
   exact Classical.byContradiction q351)

end Shape
end SAV.SeedSmall
