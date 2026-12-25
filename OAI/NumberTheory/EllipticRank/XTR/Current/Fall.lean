-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Energy
public import OAI.NumberTheory.EllipticRank.XTR.Current.Cycle

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

variable {n : ℕˢ} {I J : NSA.Obj.{0}} [Nonempty I] [Nonempty J]
variable [Testable I] [Testable J] [Testable (Draw n J)] [Testable (Toss n)]

/-- Midpoint gossip schedule. Randomness through `Draw`, using only
earlier draws in the current state; each step gossips with a new generator. -/
structure Trail (g : Net I J) (X : I → V.Flag) (ε : G.R)
    (Y : ℕˢ → Draw n J → I → V.Flag) : Prop where
  dim : V.dim = 1
  lx : Legal X
  ly : Legal Y
  unit : ∀ t x i, (Y t x i).Within 0 1
  wipe (t x) : Y t (wipe t x) = Y t x
  start (x) : Y 0 x = X
  step (t) (l : t < n) (x i) : (Y (t+1) x i).d
      ((Y t x i).mid (Y t x (g (peek t x) i))) ≤ ε

namespace Trail

variable {g : Net I J} {X : I → V.Flag} {ε : G.R} {Y : ℕˢ → Draw n J → I → V.Flag}
  (H : Trail g X ε Y)

omit [Nonempty I] [Testable J] [Testable (Toss n)] in
theorem install (dim : V.dim = 1) (go : Gossip V) (hn : n ≤ iterCap) (g : Net I J)
    (lx : Legal X) (wx : ∀ i, (X i).Within 0 1) (p : 0 < ε) :
    ∃ Y : ℕˢ → Draw n J → I → V.Flag, Trail g X ε Y := by
  obtain ⟨Z,lz,wz,z0,m,s⟩ := route (lm := by exact fun (I_1 : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑I_1)) (x : NSA.Obj.El ↑J_1 → NSA.Obj.El (fixed ℕ)) (a : Plot x) => plot_fun fun (J_2 : Probe) (r : NSA.Obj.El
                                               (↑J_2 ⟶ᵢ ↑J_1)) (x_1 : NSA.Obj.El ↑J_2 → NSA.Obj.El (Draw n J ×ᵢ I)) (a : Plot x_1) => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun
                                               (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) => ρ.1.1.1.2 × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) => (ρ.1.2, ρ.2))
                                               (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) => ρ.1.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) I) J_2)
    (Transfer.Prog.plot_read { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 } (fun
    (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun
    (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (i : Fin ρ.1.1.1.1.2) => if ↑i < ρ.1.1.2 then ρ.1.2 i else Classical.choice (wipe._proof_1 ρ)) (Transfer.Prog.plot_assumeProof
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) => Nonempty ρ.1.1.2) (Transfer.Prog.plot_push
    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin ρ.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) J_2) (Plot.app
    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) =>
    ρ.1.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty
    (Draw n J)) I) J_2) ‹Plot x_1›)))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) I) J_2) ‹Plot x_1›)))) (la := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x a => ‹Plot x›) (lb := by exact fun (I_1 : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑I_1)) (x : NSA.Obj.El ↑J_1 → NSA.Obj.El (fixed ℕ)) (a : Plot x) => plot_fun fun (J_2 : Probe) (r : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_1 : NSA.Obj.El ↑J_2 → NSA.Obj.El (Draw n J ×ᵢ I)) (a : Plot x_1) => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) => ρ.1.1.1.2 × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) I) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.1.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) I) J_2) ‹Plot x_1›))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) => ρ.1.1.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Plot.app (legal_ieval_const g J_2)
      (Transfer.Prog.plot_read { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2) // Nonempty ρ.1.1.1.2 } (fun
      (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2) // Nonempty ρ.1.1.1.2 }) => ρ.1.1.1.1.2) (fun
      (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2) // Nonempty ρ.1.1.1.2 }) => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else Classical.choice (peek._proof_1 ρ))
      (Transfer.Prog.plot_assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) => Nonempty ρ.1.1.1.2) (Transfer.Prog.plot_push
      ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin ρ.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ)
      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) J_2) (Plot.app
      (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) (legal_auto n J_2)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun
      (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.1.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
      (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun
      (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty
      (Draw n J)) I) J_2) ‹Plot x_1›))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) I) J_2) ‹Plot x_1›))))))
    (lx := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (lx J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) I) J_1) ‹Plot x›))) go hn
    (fun t (z : Draw n J ×ᵢ I) => ipair (Current.wipe t (ifst z)) (isnd z))
    (fun _ z => z) (fun t z => ipair (ifst z) (g (peek t (ifst z)) (isnd z)))
    (fun z => X (isnd z)) (fun z => wx _) (by simp) p
  have e t x i : Z t (ipair (Current.wipe t x) i) = Z t (ipair x i) := by
    simpa using m t (ipair x i)
  refine ⟨fun t x i => Z t (ipair x i), dim, lx, by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => plot_fun fun J_3 r_1 x_2 a => Plot.app (Plot.app (lz J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                                                      (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                                                      ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push
                                                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) I) J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                                      (legal_ieval_const r_1 J_3) (plot_id J_3)))) ‹Plot x_2›)), fun _ _ _ => wz _ _,
    fun t x => funext (e t x), fun x => by funext; simp [z0], fun t l x i => ?_⟩
  have e' j : Z t (ipair (Current.wipe (t+1) x) j) = Z t (ipair x j) := by
    rw [← e, wipe_step,e]
  simpa [e'] using s t l (ipair x i)

include H

omit [Testable (Toss n)] in
theorem fall (t) (l : t < n) :
    ravg (fun x => variance (Y (t+1) x)) ≤
      ravg (fun x => variance (Y t x) - edge g (Y t x) / 2) + 4*ε := by
  have ly : Legal Y := H.ly
  have c : ravg (fun x => edge g (Y t x)) =
      ravg (fun x => cost (Y t x) (g (peek t x))) :=
    (refresh (lf := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_2) (legal_auto V J_2)) (legal_auto I J_2)) (plot_proof fun i =>
                         ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (Plot.app (Plot.app (ly J_2) (legal_auto t J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) (Plot.app
       (legal_ieval_const g J_2) ‹Plot x_1›)) l (fun x j => cost (Y t x) (g j)) (by simp [H.wipe])).symm
  suffices ravg (fun x => variance (Y (t+1) x)) ≤
      ravg (fun x => variance (Y t x)) - ravg (fun x => edge g (Y t x)) / 2 + 4*ε from
    this.trans (by (suffices q0 : ∀ (i : NSA.Obj.El (Draw n J)), variance (Y t i) - edge g (Y t i) / 2 + 4 * ε ≤ variance (Y t i) - edge g (Y t i) / 2 + 4 * ε from (by
                       rename_i qi1 qi2 qi3 qi4 qi5
                       set_option backward.isDefEq.respectTransparency false in
                       let q3 := Draw n J
                       have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@legal_variance G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                         have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q5 q6) (fun (q7 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun
                         (q7 : NSA.Obj.El q1.obj) => qi3)) :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun (q9 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi1)) :); have q11 := (@legal_auto _ _ _
                         (NSA.instAllLegalEl (fixed ℕ)) t q1 :); (Plot.app q10 (Plot.app (Plot.app (ly q1) q11) q4) :)
                       let q14 : (Space.{1}) := Space.witness (internalSpace Dyn)
                       have q15 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q14 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (Y t i)) q13
                       have q16 := @instHFiniteArr _ _ (instHFiniteHFin n) (@instHFiniteOfTestable _ qi4)
                       have q17 := @instNonemptyElArr (HFin n) _ qi2
                       let q18 := HDist.measure (HDist.unif q3)
                       have q19 := @HMeasure.slim_of_testable _ q18 qi5
                       have q20 := @instModMassMeasure q3 G (HDist.unif q3)
                       have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q18) (fun i => variance (Y t i)) q15
                       have q44 := fun (q22 : Probe) (q23 : NSA.Obj.El q22.obj → NSA.Obj.El q3) (q24 : Plot q23) => have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q22 :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (GermKit.U.standard Type)) I q22 :); have q27 := (Plot.app (Plot.app (@legal_edge G κ C q22) q25) q26 :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q22 :);
                         have q30 := (plot_proof (fun (q29 : NSA.Obj.El q22.obj) => qi3) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q27 q28) (fun (q29 : NSA.Obj.El q22.obj) => qi3) q30 :); have q33 := (plot_proof (fun
                         (q32 : NSA.Obj.El q22.obj) => qi4) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q31 (fun (q32 : NSA.Obj.El q22.obj) => qi4) q33 :); have q36 := (plot_proof (fun (q35 : NSA.Obj.El q22.obj) => qi1) :);
                         have q37 := (@Plot.app _ _ _ _ _ _ _ _ q34 (fun (q35 : NSA.Obj.El q22.obj) => qi1) q36 :); have q39 := (plot_proof (fun (q38 : NSA.Obj.El q22.obj) => qi2) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ q37 (fun
                         (q38 : NSA.Obj.El q22.obj) => qi2) q39 :); have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) g q22 :); have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q22 :);
                         (Plot.app (Plot.app q40 q41) (Plot.app (Plot.app (ly q22) q42) q24) :)
                       have q45 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q14 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge g (Y t i)) q44
                       have q46 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q18) (fun i => edge g (Y t i)) q45
                       have q47 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       have q48 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                       have q49 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q19) (4 * ε) rfl
                       have q50 := Sums.add _ (Sums.sub _ q21 (Sums.div _ 2 q46)) q49
                       have q78 := fun (q51 : Probe) (q52 : NSA.Obj.El q51.obj → NSA.Obj.El q3) (q53 : Plot q52) => have q54 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q51 :); have q55 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (GermKit.U.standard Type)) I q51 :); have q56 := (Plot.app (Plot.app (@legal_variance G κ C q51) q54) q55 :); have q58 := (plot_proof (fun (q57 : NSA.Obj.El q51.obj) => qi3) :);
                         have q59 := (@Plot.app _ _ _ _ _ _ _ _ q56 (fun (q57 : NSA.Obj.El q51.obj) => qi3) q58 :); have q61 := (plot_proof (fun (q60 : NSA.Obj.El q51.obj) => qi1) :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ q59 (fun
                         (q60 : NSA.Obj.El q51.obj) => qi1) q61 :); have q63 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q51 :); have q64 := (Plot.app q62 (Plot.app (Plot.app (ly q51) q63) q53) :); have q65 := (Plot.app (Plot.app
                         (@legal_edge G κ C q51) q54) q55 :); have q66 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q51 :); have q67 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q65 q66) (fun
                         (q57 : NSA.Obj.El q51.obj) => qi3) q58 :); have q69 := (plot_proof (fun (q68 : NSA.Obj.El q51.obj) => qi4) :); have q70 := (@Plot.app _ _ _ _ _ _ _ _ q67 (fun (q68 : NSA.Obj.El q51.obj) => qi4) q69 :);
                         have q71 := (@Plot.app _ _ _ _ _ _ _ _ q70 (fun (q60 : NSA.Obj.El q51.obj) => qi1) q61 :); have q73 := (plot_proof (fun (q72 : NSA.Obj.El q51.obj) => qi2) :); have q74 := (@Plot.app _ _ _ _ _ _ _ _ q71 (fun
                         (q72 : NSA.Obj.El q51.obj) => qi2) q73 :); have q75 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) g q51 :); have q76 := (Plot.app (Plot.app q74 q75) (Plot.app (Plot.app (ly q51) q63) q53) :);
                         (Plot.app (Plot.app (@Scale.legal_sub G q51) q64) (Plot.app (@Scale.legal_div_const G 2 q51) q76) :)
                       have q79 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q14 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (Y t i) - edge g
                         (Y t i) / 2) q78
                       have q80 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q18) (fun i => variance (Y t i) - edge g (Y t i) / 2) q79
                       have q81 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q19 q20 _ (@instSupportSupp q3 q18)
                       have q82 := @Scale.instIsStrictOrderedRingR G
                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q50 (Sums.add _ q80 q49) True.intro q0)); intro; exact le_rfl)
  rw [c]
  (suffices q0 : ∀ (i : NSA.Obj.El (Draw n J)), variance (Y (t + 1) i) ≤ variance (Y t i) - cost (Y t i) (ieval g (peek t i)) / 2 + 4 * ε from (by
      rename_i qi1 qi2 qi3 qi4 qi5
      set_option backward.isDefEq.respectTransparency false in
      let q3 := Draw n J
      have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@legal_variance G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q5 q6) (fun (q7 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => qi3)) :);
        have q10 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun (q9 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi1)) :); have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (t + 1) q1 :);
        (Plot.app q10 (Plot.app (Plot.app (ly q1) q11) q4) :)
      let q14 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q15 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q14 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (Y (t + 1) i)) q13
      have q16 := @instHFiniteArr _ _ (instHFiniteHFin n) (@instHFiniteOfTestable _ qi4)
      have q17 := @instNonemptyElArr (HFin n) _ qi2
      let q18 := HDist.measure (HDist.unif q3)
      have q19 := @HMeasure.slim_of_testable _ q18 qi5
      have q20 := @instModMassMeasure q3 G (HDist.unif q3)
      have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q18) (fun i => variance (Y (t + 1) i)) q15
      have q36 := fun (q22 : Probe) (q23 : NSA.Obj.El q22.obj → NSA.Obj.El q3) (q24 : Plot q23) => have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q22 :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q22 :); have q27 := (Plot.app (Plot.app (@legal_variance G κ C q22) q25) q26 :); have q29 := (plot_proof (fun (q28 : NSA.Obj.El q22.obj) => qi3) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun
        (q28 : NSA.Obj.El q22.obj) => qi3) q29 :); have q32 := (plot_proof (fun (q31 : NSA.Obj.El q22.obj) => qi1) :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ q30 (fun (q31 : NSA.Obj.El q22.obj) => qi1) q32 :); have q34 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed ℕ)) t q22 :); (Plot.app q33 (Plot.app (Plot.app (ly q22) q34) q24) :)
      have q37 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q14 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (Y t i)) q36
      have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q18) (fun i => variance (Y t i)) q37
      have q56 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)))
      have q61 := fun (q39 : Probe) (q40 : NSA.Obj.El q39.obj → NSA.Obj.El q3) (q41 : Plot q40) => have q42 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q39 :); have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q39 :); have q44 := (Plot.app (Plot.app (@legal_cost G κ C q39) q42) q43 :); have q46 := (plot_proof (fun (q45 : NSA.Obj.El q39.obj) => qi3) :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ q44 (fun
        (q45 : NSA.Obj.El q39.obj) => qi3) q46 :); have q49 := (plot_proof (fun (q48 : NSA.Obj.El q39.obj) => qi1) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun (q48 : NSA.Obj.El q39.obj) => qi1) q49 :); have q51 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed ℕ)) t q39 :); have q52 := (Plot.app q50 (Plot.app (Plot.app (ly q39) q51) q41) :); have q54 := (fun (q53 : NSA.Obj.El q39.obj) => @peek._proof_2 n _ qi2 t (q40 q53) :); have q57 := (@legal_auto _ _ _ q56
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty J) t) n) q39 :); have q58 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q57 q41 :); have q59 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Nonempty ρ.1.1.1.2) _ _ (fun
        (q55 : NSA.Obj.El q39.obj) => qi2) q58 :); have q60 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const J (HPerm I) g q39) (fun i => peek t (q40 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 q59) :); (Plot.app q52 q60 :)
      have q62 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q14 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => cost (Y t i) (ieval g (peek t i))) q61
      have q63 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q18) (fun i => cost (Y t i) (ieval g (peek t i))) q62
      have q64 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q65 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q66 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q19) (4 * ε) rfl
      have q67 := Sums.add _ (Sums.sub _ q38 (Sums.div _ 2 q63)) q66
      have q68 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q19 q20 _ (@instSupportSupp q3 q18)
      have q69 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q21 q67 True.intro q0)); intro x
  exact variance_step H.dim (by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto t I_1)) (legal_auto x I_1)) (by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto (t + 1) I_1)) (legal_auto x I_1)) (H.unit t x) (H.unit _ x)
    (H.step t l x)

omit [Nonempty I] [Testable J] [Testable (Draw n J)] in
theorem unfold_trail (m : G.Mod n) (w : V.Flag) (wx : w.Within 0 1)
    (x : Draw n J) (i : I) :
    e w (Y n x i) ≤ ravg (fun y => e w (X (walk g n x y i))) + G.res n * (2*ε) := by
  have ly : Legal Y := H.ly
  have lx : Legal X := H.lx
  have h := propagate (lf := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El I → Scale.R G) fun J_1 r x_1 a => plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => Scale.R G)
                                  fun J_2 r x_2 a => Plot.app (α := fun i => Scale.R G) (β := fun i x => Scale.R G) (f := fun i y => e w (Y (x_1 (ieval r i)) x (x_2 i)) - y) (Plot.app (α := fun i => Scale.R G) (β := fun i x =>
                                  Scale.R G → Scale.R G) (Scale.legal_sub J_2) (x := fun i => e w (Y (x_1 (ieval r i)) x (x_2 i))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x => Scale.R G) (Plot.app (α := fun i => Obj.Flag V)
                                  (β := fun i x => Obj.Flag V → Scale.R G) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => Obj.Flag x → Obj.Flag x → Scale.R G) (legal_e J_2) (legal_auto V J_2)) (legal_auto w J_2)) (x := fun i => Y (x_1
                                  (ieval r i)) x (x_2 i)) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Obj.Flag V) (f := fun i => Y (x_1 (ieval r i)) x) (Plot.app (α := fun i => NSA.Obj.El (Draw n J)) (β := fun i x =>
                                  NSA.Obj.El I → Obj.Flag V) (f := fun i => Y (x_1 (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El (Draw n J) → NSA.Obj.El I → Obj.Flag V) (ly J_2) (x := fun i => x_1
                                  (ieval r i)) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El (fixed ℕ)) (T := internalSpace Dyn) (f := fun x => x_1) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℕ)) ‹Plot
                                  (α := fun i => NSA.Obj.El (fixed ℕ)) (S := internalSpace Dyn) x_1› J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r J_2) (plot_id J_2))))
                                  (legal_auto x J_2)) (x := fun i => x_2 i) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x_2›))) (x := fun i => ravg (I := Toss n) fun y => e w (X (HEquiv.eval (walk g (x_1 (ieval r i)) x y)
                                  (x_2 i)))) (Plot.app (α := fun i => NSA.Obj.El (Toss n) → Scale.R G) (β := fun i x => Scale.R G) (f := fun i => ravg) (Plot.app (α := fun i => Nonempty (NSA.Obj.El (Toss n))) (β := fun i x => (NSA.Obj.El
    (Toss n) → Scale.R G) → Scale.R G) (f := fun i => @ravg G (Toss n) instHFiniteArr) (Plot.app (α := fun i => HFinite (Toss n)) (β := fun i x => [Nonempty (NSA.Obj.El (Toss n))] → (NSA.Obj.El (Toss n) → Scale.R G) → Scale.R G) (Plot.app
    (α := fun i => Testable (Toss n)) (β := fun i x => [HFinite (Toss n)] → [Nonempty (NSA.Obj.El (Toss n))] → (NSA.Obj.El (Toss n) → Scale.R G) → Scale.R G) (Plot.app (α := fun i => Obj) (β := fun i x =>
    [Testable x] → [HFinite x] → [Nonempty (NSA.Obj.El x)] → (NSA.Obj.El x → Scale.R G) → Scale.R G) (legal_ravg J_2) (legal_auto (Toss n) J_2)) (x := fun i => ‹Testable (Toss n)›) (plot_proof (p := fun i => Testable (Toss n)) fun i =>
    ‹Testable (Toss n)›)) (x := fun i => instHFiniteArr) (plot_proof (p := fun i => HFinite (Toss n)) fun i => instHFiniteArr)) (x := fun i => packet_nonempty) (plot_proof (p := fun i => Nonempty (NSA.Obj.El (Toss n))) fun i =>
    packet_nonempty)) (x := fun i y => e w (X (HEquiv.eval (walk g (x_1 (ieval r i)) x y)
    (x_2 i)))) (plot_fun (α := fun i => NSA.Obj.El (Toss n)) (β := fun i x => Scale.R G) fun J_3 r_1 x_3 a => Plot.app (α := fun i => Obj.Flag V) (β := fun i x => Scale.R G) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x => Obj.Flag V → Scale.R G) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => Obj.Flag x → Obj.Flag x → Scale.R G) (legal_e J_3) (legal_auto V J_3)) (legal_auto w J_3)) (x := fun i => X (HEquiv.eval (walk g (x_1 (ieval r (ieval r_1 i))) x (x_3 i)) (x_2 (ieval r_1 i)))) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Obj.Flag V) (lx J_3) (x := fun i => HEquiv.eval (walk g (x_1 (ieval r (ieval r_1 i))) x (x_3 i)) (x_2 (ieval r_1 i))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_3) (Transfer.Prog.plot_read ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec (motive := fun x => Equiv.Perm ρ.1.1.1.1.1.1.2) 1 (fun i p => if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2) = false then 1 else ρ.1.1.2 (ρ.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2)) else p) ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) n) J_3) ‹Plot (α := fun i => NSA.Obj.El (Toss n)) (S := internalSpace Dyn) x_3›) (legal_auto J J_3)) (legal_auto g J_3)) (legal_auto x J_3)) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El (fixed ℕ)) (T := internalSpace Dyn) (f := fun x => x_1) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℕ)) ‹Plot (α := fun i => NSA.Obj.El (fixed ℕ)) (S := internalSpace Dyn) x_1› J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1)
    (legal_ieval_const r J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_1 J_3)
      (plot_id J_3))))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El I) (T := internalSpace Dyn) (f := fun x => x_2) (Plot.asLegal (α := fun i => NSA.Obj.El I) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x_2› J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_1 J_3) (plot_id J_3))))))))) m
    (f := fun t j => e w (Y t x j) - ravg (fun y => e w (X (walk g t x y j))))
    (a := 0) (r := 2*ε) (by simp [H.start]) ?_ n le_rfl i
  · linarith only [h]
  · intro t l j p hp
    rw [walk_mean (lf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (legal_auto w J)) (Plot.app (lx J) ‹Plot x›)) g l x j (fun i => e w (X i))]
    have b := step_one H.dim (H.unit _ _ _) wx (H.step t l x j)
    simp only [← e_comm w] at b
    linarith only [b,hp j,hp (g (peek t x) j), e_nonneg (Y t x j) (Y t x (g (peek t x) j))]

theorem lag (m : G.Mod n) :
    variance X ≤ 4 * ravg (fun x => variance (Y n x)) +
      6 * (edge (power (n := n) g) X + G.res n * (2*ε)) := by
  have ly : Legal Y := H.ly
  have lx : Legal X := H.lx
  unfold edge
  simp only [power_eq]
  rw [ravg_pair (hf := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El (Route n J)) (β := fun i x => Scale.R G) fun J_1 r x a => Plot.app (α := fun i => NSA.Obj.El I → Scale.R G) (β := fun i x => Scale.R G) (f := fun i => ravg)
                            (Plot.app (α := fun i => Nonempty (NSA.Obj.El I)) (β := fun i x => (NSA.Obj.El I → Scale.R G) → Scale.R G) (f := fun i => @ravg G I instHFiniteOfTestable) (Plot.app (α := fun i => HFinite I) (β := fun i x =>
                            [Nonempty (NSA.Obj.El I)] → (NSA.Obj.El I → Scale.R G) → Scale.R G) (Plot.app (α := fun i => Testable I) (β := fun i x => [HFinite I] → [Nonempty (NSA.Obj.El I)] → (NSA.Obj.El I → Scale.R G) → Scale.R G)
                            (Plot.app (α := fun i => Obj) (β := fun i x => [Testable x] → [HFinite x] → [Nonempty (NSA.Obj.El x)] → (NSA.Obj.El x → Scale.R G) → Scale.R G) (legal_ravg J_1) (legal_auto I J_1)) (x := fun i => ‹Testable I›)
                            (plot_proof (p := fun i => Testable I) fun i => ‹Testable I›)) (x := fun i => instHFiniteOfTestable) (plot_proof (p := fun i => HFinite I) fun i => instHFiniteOfTestable)) (x := fun i => ‹Nonempty
                            (NSA.Obj.El I)›) (plot_proof (p := fun i => Nonempty (NSA.Obj.El I)) fun i => ‹Nonempty (NSA.Obj.El I)›)) (x := fun i i_1 => Flag.d (X i_1) (X (HEquiv.eval (walk g n (ifst (x i)) (isnd (x i))) i_1)) ^ 2)
                            (plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => Scale.R G) fun J_2 r x_1 a => Plot.app (α := fun i => Scale.R G) (β := fun i x => Scale.R G) (Scale.legal_pow 2 J_2) (x := fun i => Flag.d (X (x_1 i)) (X
    (HEquiv.eval (walk g n (ifst (x (ieval r i))) (isnd (x (ieval r i)))) (x_1 i)))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x => Scale.R G) (f := fun i => Flag.d (X (x_1 i))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x =>
    Obj.Flag V → Scale.R G) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => Obj.Flag x → Obj.Flag x → Scale.R G) (Flag.legal_d J_2) (legal_auto V J_2)) (x := fun i => X (x_1 i)) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x =>
    Obj.Flag V) (lx J_2) (x := fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x_1›)) (x := fun i => X (HEquiv.eval (walk g n (ifst (x (ieval r i))) (isnd (x (ieval r i)))) (x_1 i))) (Plot.app (α := fun i =>
    NSA.Obj.El I) (β := fun i x => Obj.Flag V) (lx J_2) (x := fun i => HEquiv.eval (walk g n (ifst (x (ieval r i))) (isnd (x (ieval r i)))) (x_1 i)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Transfer.Prog.plot_read
    ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec (motive := fun x =>
      Equiv.Perm ρ.1.1.1.1.1.1.2) 1 (fun i p => if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2) = false then 1 else ρ.1.1.2 (ρ.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2)) else p) ρ.2) (Transfer.Prog.plot_push
      ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push
      ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push
      ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) n) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) (Toss n)) J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El (Route n J)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i =>
      NSA.Obj.El (Route n J)) ‹Plot (α := fun i => NSA.Obj.El (Route n J)) (S := internalSpace Dyn) x› J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r J_2) (plot_id J_2))))))
      (legal_auto J J_2)) (legal_auto g J_2)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
      ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) (Toss n)) J_2)
      (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El (Route n J)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El (Route n J)) ‹Plot (α := fun i => NSA.Obj.El (Route n J))
      (S := internalSpace Dyn) x› J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r J_2) (plot_id J_2)))))) (legal_auto n J_2)))) ‹Plot (α := fun i => NSA.Obj.El I)
    (S := internalSpace Dyn) x_1›)))))) _]
  simp only [ifst_ipair,isnd_ipair]
  (suffices q0 : ∀ (i : NSA.Obj.El (Draw n J)), @LE.le (Scale.R G) _ (variance X) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (4 * variance (Y n i)) (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _ 6 (@HAdd.hAdd (Scale.R G)
     (Scale.R G) (Scale.R G) _ (@ravg G (Toss n) instHFiniteOfTestable _ (fun j => ravg fun i_1 => Flag.d (X i_1) (X (HEquiv.eval (walk g n i j) i_1)) ^ 2)) (Scale.res G (hnatCast n) * (2 * ε))))) from (by
      rename_i qi1 qi2 qi3 qi4 qi5 qi6
      set_option backward.isDefEq.respectTransparency false in
      let q1 := Draw n J
      have q2 := @instHFiniteArr _ _ (instHFiniteHFin n) (@instHFiniteOfTestable _ qi4)
      have q3 := @instNonemptyElArr (HFin n) _ qi2
      let q4 := HDist.measure (HDist.unif q1)
      have q5 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q4 qi5)
      have q6 := @Display.probability _ _ _ _ _ _ q5 (variance X) rfl
      let q10 : (Space.{1}) := internalSpace Dyn
      have q21 := fun (q7 : Probe) (q8 : NSA.Obj.El q7.obj → NSA.Obj.El q1) (q9 : Plot q8) => have q11 := (Plot.app (@legal_variance G κ C q7) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q7) :); have q12 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (GermKit.U.standard Type)) I q7 :); have q14 := (plot_proof (fun (q13 : NSA.Obj.El q7.obj) => qi3) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q11 q12) (fun (q13 : NSA.Obj.El q7.obj) => qi3) q14 :);
        have q17 := (plot_proof (fun (q16 : NSA.Obj.El q7.obj) => qi1) :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ q15 (fun (q16 : NSA.Obj.El q7.obj) => qi1) q17 :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q7 :);
        (Plot.app q18 (Plot.app (Plot.app (ly q7) q19) q9) :)
      let q22 := Space.witness q10
      have q23 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) q10 q22 (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (Y n i)) q21
      have q24 := @HMeasure.slim_of_testable _ q4 qi5
      have q25 := @instModMassMeasure q1 G (HDist.unif q1)
      have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q4) (fun i => variance (Y n i)) q23
      have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q64 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q69 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × ℕ)))
      have q88 := @instHFiniteOfTestable _ qi3
      have q90 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El q1) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Toss n) q28 :); have q33 := (plot_proof (fun
        (q32 : NSA.Obj.El q28.obj) => qi6) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q28) q31) (fun (q32 : NSA.Obj.El q28.obj) => qi6) q33 :); have q36 := (fun (q35 : NSA.Obj.El q28.obj) =>
        @instHFiniteOfTestable _ qi6 :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ q34 q36 (plot_proof q36) :); have q39 := (fun (q38 : NSA.Obj.El q28.obj) => @packet_nonempty (HFin n) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ q37 q39
        (plot_proof q39) :); have q87 := (fun (q41 : Probe) (q42 : NSA.Obj.El (Arr q41.obj q28.obj)) (q43 : NSA.Obj.El q41.obj → NSA.Obj.El (Toss n)) (q44 : Plot q43) => have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q41 :); have q47 := (plot_proof (fun (q46 : NSA.Obj.El q41.obj) => qi3) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q41) q45) (fun (q46 : NSA.Obj.El q41.obj) => qi3) q47 :);
        have q50 := (fun (q49 : NSA.Obj.El q41.obj) => @instHFiniteOfTestable _ qi3 :); have q51 := (@Plot.app _ _ _ _ _ _ _ _ q48 q50 (plot_proof q50) :); have q53 := (plot_proof (fun (q52 : NSA.Obj.El q41.obj) => qi1) :);
        have q54 := (@Plot.app _ _ _ _ _ _ _ _ q51 (fun (q52 : NSA.Obj.El q41.obj) => qi1) q53 :); have q85 := (fun (q55 : Probe) (q56 : NSA.Obj.El (Arr q55.obj q41.obj)) (q57 : NSA.Obj.El q55.obj → NSA.Obj.El I) (q58 : Plot q57) =>
        have q59 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q55 :); have q60 := (Plot.app (Plot.app (@Flag.legal_d G κ C q55) q59) (Plot.app (lx q55) q58) :); have q63 := (fun (q61 : NSA.Obj.El q55.obj) => @HEquiv.eval._proof_1 I I
        (walk g n (q29 (ieval q42 (ieval q56 q61))) (q43 (ieval q56 q61))) (q57 q61) :); have q65 := (@legal_auto _ _ _ q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) q55 :); have q68 := (fun (q66 : NSA.Obj.El q55.obj) => @walk._proof_1 n I J g n (q29 (ieval q42 (ieval q56 q66))) (q43
        (ieval q56 q66)) :); have q70 := (@legal_auto _ _ _ q69 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) n) q55 :);
        have q71 := (Plot.app (@legal_ieval_const q55.obj q41.obj q56 q55) (plot_id q55) :); have q72 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2 → Bool) q70 (Plot.app (Plot.asLegal q44 q55) q71) :); have q73 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (GermKit.U.standard Type)) J q55 :); have q74 := (Transfer.Prog.plot_push _ (fun ρ => Type) q72 q73 :); have q75 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) g q55 :);
        have q76 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q74 q75 :); have q77 := (Plot.app (@legal_ieval_const q41.obj q28.obj q42 q55) q71 :); have q78 := (Transfer.Prog.plot_push _ (fun ρ =>
        Fin ρ.1.1.1.2 → ρ.1.2) q76 (Plot.app (Plot.asLegal q30 q55) q77) :); have q79 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q55 :); have q80 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 (Transfer.Prog.plot_push _ (fun ρ =>
        ℕ) q78 q79) :); have q81 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk g n (q29 (ieval q42 (ieval q56 i))) (q43 (ieval q56 i))) q65 q80 :); have q82 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.1.2) q81 q58 :); have q83 := (@Plot.app _ _ _ _ _ _ _ _ (lx q55) (fun i => HEquiv.eval (walk g n (q29 (ieval q42 (ieval q56 i))) (q43 (ieval q56 i))) (q57 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 q82) :); (Plot.app
        (@Scale.legal_pow G 2 q55) (Plot.app q60 q83) :) :); have q86 := (@plot_fun q41 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q10 q22 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i i_1 => Flag.d (X i_1) (X (HEquiv.eval (walk g n (q29 (ieval q42 i)) (q43 i)) i_1)) ^ 2 :) q85 :); (Plot.app q54 q86 :) :); have q89 := (@plot_fun q28 (fun i => NSA.Obj.El (Toss n)) (fun i x => Scale.R G) q10 q22 (fun i =>
        instLawElInternalSpaceDyn (Toss n)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg fun i_1 => Flag.d (X i_1) (X (HEquiv.eval (walk g n (q29 i) j) i_1)) ^ 2 :) q87 :); (Plot.app q40 q89 :)
      have q91 := @instHFiniteOfTestable _ qi6
      have q92 := @packet_nonempty (HFin n)
      have q93 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) q10 q22 (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) ((fun i => ravg fun j => ravg fun i_1 => Flag.d (X i_1) (X (HEquiv.eval
        (walk g n i j) i_1)) ^ 2 : (NSA.Obj.El q1 → Scale.R G)) :) q90
      have q94 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q4) ((fun i => ravg fun j => ravg fun i_1 => Flag.d (X i_1) (X (HEquiv.eval (walk g n i j) i_1)) ^ 2 : (NSA.Obj.El q1 → Scale.R G)) :) q93
      have q95 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q96 := @Display.probability _ _ _ _ _ _ q5 (Scale.res G (hnatCast n) * (2 * ε)) rfl
      have q97 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
      have q98 := Sums.add _ (Sums.mul_left _ 4 q26) (Sums.mul_left _ 6 (Sums.add _ q94 q96))
      have q99 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q24 q25 _ (@instSupportSupp q1 q4)
      have q100 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q6 q98 True.intro q0)); intro x
  refine (variance_via lx (ly := by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto n I_1)) (legal_auto x I_1)) (Y := Y n x)).trans ?_
  gcongr
  rw [ravg_swap (hf := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El (Toss n)) (β := fun i x => NSA.Obj.El I → Scale.R G) fun J_1 r x_1 a => plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => Scale.R G) fun J_2 r x_2 a =>
                            Plot.app (α := fun i => Scale.R G) (β := fun i x => Scale.R G) (Scale.legal_pow 2 J_2) (x := fun i => Flag.d (X (x_2 i)) (X (HEquiv.eval (walk g n x (x_1 (ieval r i))) (x_2 i)))) (Plot.app (α := fun i =>
    Obj.Flag V) (β := fun i x => Scale.R G) (f := fun i => Flag.d (X (x_2 i))) (Plot.app (α := fun i => Obj.Flag V) (β := fun i x => Obj.Flag V → Scale.R G) (Plot.app (α := fun i => HX.Obj C) (β := fun i x =>
    Obj.Flag x → Obj.Flag x → Scale.R G) (Flag.legal_d J_2) (legal_auto V J_2)) (x := fun i => X (x_2 i)) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Obj.Flag V) (lx J_2) (x := fun i => x_2 i) ‹Plot (α := fun i => NSA.Obj.El I)
    (S := internalSpace Dyn) x_2›)) (x := fun i => X (HEquiv.eval (walk g n x (x_1 (ieval r i))) (x_2 i))) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Obj.Flag V) (lx J_2) (x := fun i => HEquiv.eval (walk g n x (x_1
    (ieval r i))) (x_2 i)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Transfer.Prog.plot_read
    ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec (motive := fun x =>
    Equiv.Perm ρ.1.1.1.1.1.1.2) 1 (fun i p => if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2) = false then 1 else ρ.1.1.2 (ρ.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2)) else p) ρ.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push
    ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push
    ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) n) J_2) (Plot.app (α := fun i =>
    NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El (Toss n)) (T := internalSpace Dyn) (f := fun x => x_1) (Plot.asLegal (α := fun i => NSA.Obj.El (Toss n)) ‹Plot (α := fun i => NSA.Obj.El (Toss n)) (S := internalSpace Dyn) x_1› J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r J_2) (plot_id J_2)))) (legal_auto J J_2)) (legal_auto g J_2)) (legal_auto x J_2)) (legal_auto n J_2)))) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x_2›))))) (fun y i => (X i).d (X (walk g n x y i))^2)]
  (suffices q0 : ∀ (i : NSA.Obj.El I), @LE.le (Scale.R G) _ (e (Y n x i) (X i)) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@ravg G (Toss n) instHFiniteOfTestable _ (fun i_1 => Flag.d (X i) (X (HEquiv.eval (walk g n x i_1) i)) ^ 2))
     (Scale.res G (hnatCast n) * (2 * ε))) from (by
      rename_i qi1 _ qi2 _ _ qi3
      set_option backward.isDefEq.respectTransparency false in
      have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Draw n J)) x q1 :); have q7 := (Plot.app q4 (Plot.app (Plot.app (Plot.app (ly q1) q5) q6) q3) :); (Plot.app q7 (Plot.app (lx q1) q3) :)
      let q9 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q10 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Y n x i) (X i)) q8
      have q11 := @instHFiniteOfTestable _ qi2
      let q12 := HDist.measure (HDist.unif I)
      have q13 := @HMeasure.slim_of_testable _ q12 qi2
      have q14 := @instModMassMeasure I G (HDist.unif I)
      have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q12) (fun i => e (Y n x i) (X i)) q10
      have q40 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q44 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × ℕ)))
      have q61 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Toss n) q16 :); have q21 := (plot_proof (fun
        (q20 : NSA.Obj.El q16.obj) => qi3) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q16) q19) (fun (q20 : NSA.Obj.El q16.obj) => qi3) q21 :); have q24 := (fun (q23 : NSA.Obj.El q16.obj) =>
        @instHFiniteOfTestable _ qi3 :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 q24 (plot_proof q24) :); have q27 := (fun (q26 : NSA.Obj.El q16.obj) => @packet_nonempty (HFin n) :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q25 q27
        (plot_proof q27) :); have q59 := (fun (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q16.obj)) (q31 : NSA.Obj.El q29.obj → NSA.Obj.El (Toss n)) (q32 : Plot q31) => have q33 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q29 :);
        have q34 := (Plot.app (@legal_ieval_const q29.obj q16.obj q30 q29) (plot_id q29) :); have q35 := (Plot.app (lx q29) (Plot.app (Plot.asLegal q18 q29) q34) :); have q36 := (Plot.app (Plot.app (@Flag.legal_d G κ C q29) q33) q35 :);
        have q39 := (fun (q37 : NSA.Obj.El q29.obj) => @HEquiv.eval._proof_1 I I (walk g n x (q31 q37)) (q17 (ieval q30 q37)) :); have q41 := (@legal_auto _ _ _ q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) q29 :); have q43 := (fun (q42 : NSA.Obj.El q29.obj) => @walk._proof_1 n I J g n x (q31 q42) :);
        have q45 := (@legal_auto _ _ _ q44 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) n) q29 :);
        have q46 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2 → Bool) q45 q32 :); have q47 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q29 :); have q48 := (Transfer.Prog.plot_push _ (fun ρ => Type) q46 q47 :);
        have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I J)) g q29 :); have q50 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q48 q49 :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (Draw n J)) x q29 :); have q52 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q50 q51 :); have q53 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q29 :); have q54 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q43
        (Transfer.Prog.plot_push _ (fun ρ => ℕ) q52 q53) :); have q55 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk g n x (q31 i)) q41 q54 :); have q56 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q55
        (Plot.app (Plot.asLegal q18 q29) q34) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ (lx q29) (fun i => HEquiv.eval (walk g n x (q31 i)) (q17 (ieval q30 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q56) :); (Plot.app
        (@Scale.legal_pow G 2 q29) (Plot.app q36 q57) :) :); have q60 := (@plot_fun q16 (fun i => NSA.Obj.El (Toss n)) (fun i x => Scale.R G) (internalSpace Dyn) q9 (fun i => instLawElInternalSpaceDyn (Toss n)) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (X (q17 i)) (X (HEquiv.eval (walk g n x i_1) (q17 i))) ^ 2 :) q59 :); (Plot.app q28 q60 :)
      have q62 := @instHFiniteOfTestable _ qi3
      have q63 := @packet_nonempty (HFin n)
      have q64 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (X i) (X (HEquiv.eval
        (walk g n x i_1) i)) ^ 2 :) q61
      have q65 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q12) (fun i => ravg fun i_1 => Flag.d (X i) (X (HEquiv.eval (walk g n x i_1) i)) ^ 2 :) q64
      have q66 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q67 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q13) (Scale.res G (hnatCast n) * (2 * ε)) rfl
      have q68 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportSupp I q12)
      have q69 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q15 (Sums.add _ q65 q67) True.intro q0)); intro i
  rw [e_comm]
  exact H.unfold_trail m _ (by rw [← H.start x]; exact H.unit _ _ _) _ _
