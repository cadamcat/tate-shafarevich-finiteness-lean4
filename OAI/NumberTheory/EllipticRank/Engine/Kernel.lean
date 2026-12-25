-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Move

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor
variable (H)

/-- Kernel ticket, by eye at negative offset (or zero). -/
def kernel (E : H.Ticket A) (d : Tick G) : H.Ticket A :=
  E.plus (Budget.see_ok (H.sense_eye A) d.neg_mod E.good)

theorem legal_kernel : Legal (@kernel _ _ _ _ H) := by unfold kernel; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → K.Wire) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : Obj.El (↑J_1 ⟶ᵢ ↑J))
                                                         (x_1 : (j : Obj.El ↑J_1) → Ticket H (x (ieval r j))) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : Obj.El ↑J_2 → Tick G) (a : Plot x_2) => Plot.app
                                                         (Plot.app (Plot.app (Plot.app (Card.legal_plus J_2) (Plot.app (H.legal_port J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) (fun
  (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) => Finset ρ.1.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) => {ρ.2}) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun (ρ : (_ : PUnit.{1}) × Type 1) => ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) J_2) (Transfer.Prog.plot_read
  ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun
  (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) => Alphabet.Claim ρ.1.1.1.1.2) (fun
  (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) => { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.plot_push
  ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (Transfer.Prog.plot_push
  ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) => ℝ) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun
  (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) => ρ.1.2.Sensor ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun
  (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_2) (Plot.app (H.legal_port J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
  (Plot.app (H.legal_eye J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun
  (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
                                                                  (legal_auto Transfer.Prog.empty J_2)
                                                                    (plot_val ‹Plot x_2›)))) (Plot.app (Plot.app (Card.legal_x J_2) (Plot.app (H.legal_port J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))) (plot_proof fun (i : Obj.El ↑J_2) => (fun {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G} (H : Motor b K) {A : K.Wire} (E : Ticket H A) (d : Tick G) => Budget.see_ok (H.sense_eye A) (Tick.neg_mod d) E.good) H (x_1 (ieval r_1 i)) (x_2 i))

end Motor

namespace Tick

variable (d : Tick G)

theorem killed {x : H.Signal A} (hx : H.Live o x) :
    d.run (H.pin o x) = 0 ↔ H.Silent o {see (H.eye A) (-d.val) x} := by
  rw [d.run_pin hx,(hx.hop d.mod).pin_eq_zero]
  simpa using (silent_tick (M := H.toMarket) (o := o)
    (g := {see (H.eye A) (-d.val) x}) d.mod)

theorem mem_kernel (E : H.Ticket A) (p : H.model.Pin o A) :
    p ∈ₕ H.zone (H.kernel E d) ↔ p ∈ₕ H.zone E ∧ d.run p = 0 := by
  rw [H.mem_zone,H.mem_zone]
  simp only [kernel,Card.plus,Op.load_sup,Op.load_only,Op.run_see,Silent.both_iff]
  constructor
  · rintro ⟨i,w,⟨g,h⟩,rfl⟩
    exact ⟨⟨i,w,g,rfl⟩,(d.killed (w.plays.live E.good)).mpr h⟩
  · rintro ⟨⟨i,w,g,rfl⟩,h⟩
    exact ⟨i,w,⟨g,(d.killed (w.plays.live E.good)).mp h⟩,rfl⟩

/-- Rank-nullity. Length of image via output test corresponds in the original ticket
to the extra test in the kernel ticket. -/
theorem dim_move (E : H.Ticket A) :
    H.dim (E.move d.mod) = H.dim E - H.dim (H.kernel E d) := by
  have k : H.Knows ⊤ (E.full (H.eye A)) {see (H.eye A) (-d.val) E.x} :=
    (Knows.of_le (E.ok_full (H.sense_eye A)) le_sup_right).earlier d.neg_mod (neg_nonpos.mpr d.nonneg)
  rw [kernel,dim_plus k,sub_sub_cancel]
  unfold delta
  rw [← H.move (E.ok.sup k.right) (Socket.id s) d.mod,
    ← H.move E.ok (Socket.id s) d.mod]
  simp [dim,width,Card.move,Card.full,Guard.move]

theorem tiny_ker_zero (tiny : G.Tiny d.val) (p : H.model.Pin o A)
    (h : d.run p = 0) : p = 0 := by
  obtain ⟨x,hx,rfl⟩ := H.rep_pin p
  rw [d.killed hx] at h
  exact hx.pin_eq_zero.mpr (h.trans ((Knows.refl h.ok).close (by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                  have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d.val) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -d.val)
                                                                    fun h => Tropic.Step.zero q4) }) 2 (-d.val) 7 rfl rfl
                                                                  have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d.val) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -d.val)
                                                                    fun h => Tropic.Step.zero q4) }) 0 d.val 7 rfl rfl
                                                                  have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d.val) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -d.val)
                                                                    fun h => Tropic.Step.zero q4) }) 3 (Tropic.Step.zero q4) 7 rfl rfl
                                                                  have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q4 d.val)
                                                                  have q9 := Tropic.Lin.ofZero _ _ false (-d.val) _ (Tropic.Lin.rzNeg _ _ _ q8)
                                                                  have q10 := Tropic.Lin.ofGood _ _ false (-d.val) true _ _ q7 rfl
                                                                  have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) d.val) (Iff.refl (¬Grow (Scale.v G) 1 d.val)) tiny
                                                                  have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d.val) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -d.val)
                                                                    fun h => Tropic.Step.zero q4) }) 1 (Tropic.Step.one q4) 7 rfl rfl
                                                                  have q21 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d.val) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -d.val)
                                                                    fun h => Tropic.Step.zero q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                                  have q23 := fun (q1 : ¬Scale.Tiny G (-d.val)) => have q13 := (fun (q12 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (-d.val)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :);
                                                                    have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) :); have q17 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4)
                                                                    (-d.val) d.val) => have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q10 (Tropic.Pack.spot (Nat.pow 7 0))
                                                                    (Tropic.Lin.ofSmall _ _ false _ false _ _ q6 q2) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q9 _ q11) 0
                                                                    (@Tropic.checked q4 _ _ 7 rfl rfl) q15 :) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) q15 :); have q20 := (Tropic.Mag.plus _ _ _ _
                                                                    (@Tropic.Mag.weak q4 _ _ _ _ _ q19 _ _ q5 (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rootMark q4 _)) _
                                                                    (@Tropic.Mag.weak q4 _ _ _ _ _ q5 _ _ q6 (Classical.byContradiction q17) q15 (@Tropic.Mag.twoMark q4 _)) :);
                                                                    have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q19 q14 q18 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                                                  exact Classical.byContradiction q23))))
