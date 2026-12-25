-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Run

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

variable {a : Target s}

/-- Shift times of card. -/
def Card.move (E : Card b a) {d} (md : G.Mod d) : Card b a :=
  ⟨E.g.move (Socket.id s) d,post (Socket.id s) d ⋆ₑ E.x,
    E.ok.move _ md,E.good.post _ md⟩

theorem Card.legal_move : Legal (@Card.move _ _ b) := by unfold move; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → Target s) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : Obj.El (↑J_1 ⟶ᵢ ↑J))
                                                           (x_1 : (j : Obj.El ↑J_1) → Card b (x (ieval r j))) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : Obj.El ↑J_2 → Obj.El (fixed ℝ))
                                                           (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : ∀ (j : Obj.El ↑J_3), Scale.Mod G (x_2 (ieval r_2 j))) (a : Plot x_3) => Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (legal_mk J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) => Alphabet.Guard ρ.1.1.2) (fun
  (ρ : (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) => Finset
  (Alphabet.Claim ρ.1.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet)
  (fixed Alphabet) Transfer.Prog.empty s) J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset
  (Alphabet.Claim ρ.1.2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) => Alphabet.Guard ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset
  (Alphabet.Claim ρ.1.2)) => Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) => Finset (Alphabet.Claim ρ.1.2))
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => Alphabet.Op ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_3)
  (Transfer.Prog.plot_read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) => Alphabet.Op ρ.1.1.2) (fun
  (ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) => Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun
  (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) => ℝ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun
                                                                    (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Socket.id s)) J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_g J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) => (ρ.1.2 ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) => Alphabet.Expr ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) => Alphabet.Op ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Transfer.Prog.plot_read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) => Alphabet.Op ρ.1.1.2) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) => Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) => ℝ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Socket.id s)) J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_x J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))) (plot_proof fun (i : Obj.El ↑J_3) =>
                                                                    (fun {s : AlphabetH} {G : Scale} {b : Budget G s} {a : Target s} (E : Card b a) {d : Obj.El (fixed ℝ)} (md : Scale.Mod G d) => Budget.Ok.move E.ok (Socket.id s) md) (x_1
                                                                      (ieval r_1 (ieval r_2 i))) (x_3 i))) (plot_proof fun (i : Obj.El ↑J_3) => (fun {s : AlphabetH} {G : Scale} {b : Budget G s} {a : Target s} (E : Card b a) {d : Obj.El (fixed ℝ)} (md : Scale.Mod G d) => Budget.Good.post E.good (Socket.id s) md) (x_1 (ieval r_1 (ieval r_2 i))) (x_3 i))

@[simp] theorem Socket.comp_right_id (i : Socket s) : i.comp (Socket.id s) = i :=
  Socket.ext _ _ (by simp)

@[simp] theorem Card.back (E : Card b a) {d} (md : G.Mod d) :
    (E.move md.neg).move md = E := by
  apply Card.ext
  · simp only [move,Guard.move_move]
    simp [Guard.move]
  · simp [move,← Op.mul_act,Op.post_mul_post]

@[simp] theorem Card.out (E : Card b a) {d} (md : G.Mod d) :
    (E.move md).move md.neg = E := by
  simpa using E.back md.neg

/-- Pure solution values before passing to points. -/
private def values (H : Motor b K) (o : Obs G) (E : H.Ticket A) (x : H.Signal A) :=
  ∃ i, H.Ready o i ∧ H.Silent o (plug i ▷ E.g) ∧ plug i ⋆ₑ E.x = x

private theorem hop_value {E : H.Ticket A} {x} {d} (md : G.Mod d) :
    values H o E x → values H o (E.move md) (hop d ⋆ₑ x) := by
  rintro ⟨i,w,g,rfl⟩
  refine ⟨_,w.tick md,?_,?_⟩
  · simpa [Card.move,Guard.tick,Guard.move,Guard.load_shift,← Op.mul_load] using g.tick md
  · simp [Card.move,hop,← Op.mul_act]

/-- Moved ticket gives image, by transporting socket solutions (in either direction
we can shift the underlying solutions before passing to points). -/
theorem Tick.mem_move (E : H.Ticket A) (d : Tick G) (p : H.model.Pin o A) :
    p ∈ₕ H.zone (E.move d.mod) ↔ ∃ q, q ∈ₕ H.zone E ∧ d.run q = p := by
  constructor
  · intro m
    obtain ⟨i,w,g,rfl⟩ := H.mem_zone.mp m
    have z := hop_value (H := H) (E := E.move d.mod) d.neg_mod ⟨i,w,g,rfl⟩
    rw [Card.out] at z
    obtain ⟨j,v,h,t⟩ := z
    exact ⟨_,H.plays_zone E v.plays h,by
      rw [d.run_pin (v.plays.live E.good), t, ← Op.mul_act,hop_hop]
      simp⟩
  · rintro ⟨_,m,rfl⟩
    obtain ⟨i,w,g,rfl⟩ := H.mem_zone.mp m
    obtain ⟨j,v,h,t⟩ := hop_value (H := H) (E := E) d.mod ⟨i,w,g,rfl⟩
    rw [d.run_pin (w.plays.live E.good),← t]
    exact H.plays_zone _ v.plays h
