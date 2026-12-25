-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Signals
public import OAI.NumberTheory.EllipticRank.Engine.LiveMany

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

variable {J : NSA.Obj.{0}} [G.Small J] {W : J → K.Wire}

namespace Motor
open Knobs
variable (H)

def rods (x : ∀ j, H.Signal (W j)) : J ⟶ᵢ exprs (H.port (pi W)) :=
  opack fun j => H.send (single W j) (x j)

/-- Tuple of expressions as expression (for legal input). -/
def pack (x : ∀ j, H.Signal (W j)) : H.Signal (pi W) :=
  haveI := G.small_hFinite J
  Expr.sum (HFinset.univ J) (H.rods x)

set_option maxRecDepth 100000 in
theorem legal_pack : Legal (@pack _ _ _ _ H) := by unfold pack rods; (set_option backward.isDefEq.respectTransparency false in
                                                                               let q6 := internalSpace Dyn
                                                                               let q14 := K.toKnobs
                                                                               let q16 := Space.hom (internalSpace Dyn) q6
                                                                               let q21 := H.toLayout
                                                                               have q49 := Scale.small_hFinite G
                                                                               have q54 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Alphabet)))
                                                                               let q85 := Space.hom q16 q6
                                                                               let q88 := Space.hom q16 q85
                                                                               exact fun (q1 : Probe) => have q90 := (fun (q2 : Probe) (q3 : Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) =>
                                                                                 have q87 := (fun (q7 : Probe) (q8 : Obj.El (NSA.Arr q7.obj q2.obj)) (q9 : ∀ (j : Obj.El q7.obj), Scale.Small G (q4 (ieval q8 j))) (q10 : Plot q9) =>
                                                                                 have q84 := (fun (q11 : Probe) (q12 : Obj.El (NSA.Arr q11.obj q7.obj)) (q13 : (j : Obj.El q11.obj) → Obj.El (q4 (ieval q8 (ieval q12 j))) → q14.Wire)
                                                                                 (q15 : Plot q13) => have q82 := (fun (q17 : Probe) (q18 : Obj.El (NSA.Arr q17.obj q11.obj)) (q19 : (j : Obj.El q17.obj) → (j_1 : Obj.El (q4 (ieval q8
                                                                                 (ieval q12 (ieval q18 j))))) → Signal H (q13 (ieval q18 j) j_1)) (q20 : Plot q19) => have q28 := (fun (q26 : Obj.El q17.obj) => @Scale.small_hFinite _ _ (q9
                                                                                 (ieval q12 (ieval q18 q26))) :); have q29 : (∀ (q22 : Obj.El q17.obj), @Transfer.Prog.Fits
                                                                                                                    ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) × (ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2))
                                                                                                                    (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i) (@Transfer.Prog.push
                                                                                                                    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Alphabet) × ρ.2.Target) × Finset ρ.1.1.2) (fun ρ =>
                                                                                                                    ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) (NSA.Arr (q4 (ieval q8 (ieval q12 (ieval q18 q22)))) (exprs (q21.port (pi (q13
                                                                                                                    (ieval q18 q22)))))) (@Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Alphabet) × ρ.2.Target) (fun ρ =>
                                                                                                                    Finset ρ.1.1.2) (HFinset (q4 (ieval q8 (ieval q12 (ieval q18 q22))))) (Transfer.Prog.push
                                                                                                                    ((_ : (_ : PUnit.{1}) × Type) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                                                                    (fun ρ => Alphabet) (fixed Alphabet) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                                                    (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q8 (ieval q12 (ieval q18 q22))))) s) (q21.port (pi (q13
                                                                                                                    (ieval q18 q22))))) (@HFinset.univ (q4 (ieval q8 (ieval q12 (ieval q18 q22)))) (q28 q22))) (opack fun j => send H (single
                                                                                                                    (q13 (ieval q18 q22)) j) (q19 q22 j))) (exprs (q21.port (pi (q13 (ieval q18 q22)))))) := (fun (q22 : Obj.El q17.obj) =>
                                                                                 let q23 := (q4 (ieval q8 (ieval q12 (ieval q18 q22))) :); have q24 := (@Scale.small_hFinite _ _ (q9 (ieval q12 (ieval q18 q22))) :); (@Expr.sum._proof_1 s
                                                                                 (q21.port (pi (q13 (ieval q18 q22)))) q23 (@HFinset.univ q23 q24) (opack fun j => send H (single (q13 (ieval q18 q22)) j) (q19 q22 j)) :) :);
                                                                                 have q30 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q17 :); have q31 := (Plot.app
                                                                                 (@legal_ieval_const q17.obj q11.obj q18 q17) (plot_id q17) :); have q32 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q17) q31 :); have q33 := (Plot.app
                                                                                 (@legal_ieval_const q7.obj q2.obj q8 q17) q32 :); have q34 := (Transfer.Prog.plot_push _ (fun ρ => Type) q30 (Plot.app (Plot.asLegal q5 q17) q33) :);
                                                                                 have q35 := (@legal_auto _ _ _ (instAllLegalEl (fixed Alphabet)) s q17 :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => Alphabet) q34 q35 :);
                                                                                 have q37 := (Plot.app (@Coherent.legal_pi _ (@Sig.coherent G K) q17) (Plot.app (Plot.asLegal q5 q17) q33) :); have q40 := (fun (q38 : Obj.El q17.obj) =>
                                                                                 @Sig.arity _ K _ (q9 (ieval q12 (ieval q18 q38))) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ q37 q40 (@plot_proof q17 _ q40) :); have q42 := (Plot.app q41
                                                                                 (Plot.app (Plot.asLegal q15 q17) q31) :); have q43 := (Plot.app (@Layout.legal_port s G b K q21 q17) q42 :); have q44 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                 ρ.2.Target) q36 q43 :); have q47 := (fun (q45 : Obj.El q17.obj) => have q46 := (@Scale.small_hFinite _ _ (q9 (ieval q12 (ieval q18 q45))) :);
                                                                                 (@HFinset.univ._proof_2 _ q46 :) :); have q48 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 (@Transfer.Prog.plot_assumeProof q17 _ _ _ _ q28 q34) :);
                                                                                 have q50 := (@Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.1.1.2) _ _ (fun (i : Obj.El q17.obj) => @HFinset.univ (q4 (ieval q8 (ieval q12 (ieval q18 i))))
                                                                                 (q49 (q4 (ieval q8 (ieval q12 (ieval q18 i)))))) q44 q48 :); have q53 := (fun (q51 : Obj.El q17.obj) => @Scale.Small.testable _ _ (q9 (ieval q12
                                                                                 (ieval q18 q51))) :); have q55 := (@legal_auto _ _ _ q54 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q17 :);
                                                                                 have q56 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2.Target) q55 q43 :); have q57 := (Transfer.Prog.plot_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q56 :);
                                                                                 have q78 := (fun (q58 : Probe) (q59 : Obj.El (NSA.Arr q58.obj q17.obj)) (q60 : (j : Obj.El q58.obj) → Obj.El (q4 (ieval q8 (ieval q12 (ieval q18
                                                                                 (ieval q59 j)))))) (q61 : Plot q60) => have q62 := (Plot.app (@legal_ieval_const q58.obj q17.obj q59 q58) (plot_id q58) :); have q63 := (Plot.app
                                                                                 (@legal_ieval_const q17.obj q11.obj q18 q58) q62 :); have q64 := (Plot.app (Plot.app (Plot.asLegal q15 q58) q63) q61 :); have q65 := (Plot.app
                                                                                 (@legal_ieval_const q11.obj q7.obj q12 q58) q63 :); have q66 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q58) q65 :); have q67 := (Plot.app
                                                                                 (@Coherent.legal_pi _ (@Sig.coherent G K) q58) (Plot.app (Plot.asLegal q5 q58) q66) :); have q70 := (fun (q68 : Obj.El q58.obj) => @Sig.arity _ K _ (q9
                                                                                 (ieval q12 (ieval q18 (ieval q59 q68)))) :); have q71 := (@Plot.app _ _ _ _ _ _ _ _ q67 q70 (@plot_proof q58 _ q70) :); have q72 := (Plot.app q71 (Plot.app
                                                                                 (Plot.asLegal q15 q58) q63) :); have q73 := (Plot.app (Plot.app (@legal_send s G b K H q58) q64) q72 :); have q74 := (Plot.app (@Coherent.legal_single _
                                                                                 (@Sig.coherent G K) q58) (Plot.app (Plot.asLegal q5 q58) q66) :); have q75 := (@Plot.app _ _ _ _ _ _ _ _ q74 q70 (@plot_proof q58 _ q70) :);
                                                                                 have q76 := (Plot.app q75 (Plot.app (Plot.asLegal q15 q58) q63) :); have q77 := (Plot.app (Plot.app (Plot.asLegal q20 q58) q62) q61 :); (Plot.app (Plot.app q73
                                                                                 (Plot.app q76 q61)) q77 :) :); have q79 := (@plot_fun q17 (fun i => Obj.El (q4 (ieval q8 (ieval q12 (ieval q18 i))))) (fun i x => Signal H (pi (q13
                                                                                 (ieval q18 i)))) (internalSpace Dyn) q6 (fun i => instLawElInternalSpaceDyn (q4 (ieval q8 (ieval q12 (ieval q18 i))))) (fun i x => instLawElInternalSpaceDyn
                                                                                 (exprs (q21.port (pi (q13 (ieval q18 i)))))) (fun i j => send H (single (q13 (ieval q18 i)) j) (q19 i j)) q78 :); have q80 := (@plot_opack _ _ (fun i => exprs
                                                                                 (q21.port (pi (q13 (ieval q18 i))))) q53 _ (Plot.app (Plot.asLegal q5 q17) q33) q57 q79 :); have q81 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                 ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q50 q80 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q81 :) :); (@plot_fun q11 (fun i => (j : Obj.El (q4 (ieval q8
                                                                                 (ieval q12 i)))) → Signal H (q13 i j)) (fun i x => Expr (q21.port (pi (q13 i)))) q16 q6 (fun i => instLawForallHom) (fun i x => instLawElInternalSpaceDyn
                                                                                 (exprs (q21.port (pi (q13 i))))) (fun (i : Obj.El q11.obj) => fun (x : (j : Obj.El (q4 (ieval q8 (ieval q12 i)))) → Signal H (q13 i j)) => @Expr.sum s
                                                                                 (q21.port (pi (q13 i))) (q4 (ieval q8 (ieval q12 i))) (@HFinset.univ (q4 (ieval q8 (ieval q12 i))) (q49 (q4 (ieval q8 (ieval q12 i))))) (opack fun j => send H
                                                                                 (single (q13 i) j) (x j))) q82 :) :); (@plot_fun q7 (fun i => Obj.El (q4 (ieval q8 i)) → q14.Wire) (fun i x => ((j : Obj.El (q4 (ieval q8 i))) → Signal H
                                                                                 (x j)) → Expr (q21.port (pi x))) q16 q85 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun (i : Obj.El q7.obj) =>
                                                                                 fun {W : Obj.El (q4 (ieval q8 i)) → q14.Wire} => fun (x : (j : Obj.El (q4 (ieval q8 i))) → Signal H (W j)) => @Expr.sum s (q21.port (pi W)) (q4 (ieval q8 i))
                                                                                 (@HFinset.univ (q4 (ieval q8 i)) (q49 (q4 (ieval q8 i)))) (opack fun j => send H (single W j) (x j))) q84 :) :); (@plot_fun q2 (fun i => Scale.Small G (q4 i))
                                                                                 (fun i x => {W : Obj.El (q4 i) → q14.Wire} → ((j : Obj.El (q4 i)) → Signal H (W j)) → Expr (q21.port (pi W))) (trivialSpace Unit) q88 (fun i =>
                                                                                 instLawTrivialSpaceUnit (Scale.Small G (q4 i))) (fun i x => instLawForallHom) (fun (i : Obj.El q2.obj) => fun [x21 : Scale.Small G (q4 i)] =>
                                                                                 fun {W : Obj.El (q4 i) → q14.Wire} => fun (x : (j : Obj.El (q4 i)) → Signal H (W j)) => @Expr.sum s (q21.port (pi W)) (q4 i) (@HFinset.univ (q4 i) (q49
                                                                                 (q4 i))) (opack fun j => send H (single W j) (x j))) q87 :) :);
                                                                                 (@plot_fun q1 (fun i => Obj) (fun i x => [Scale.Small G x] → {W : Obj.El x → q14.Wire} → ((j : Obj.El x) → Signal H (W j)) → Expr (q21.port (pi W))) q6
                                                                                    (Space.hom (trivialSpace Unit) q88) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun (i : Obj.El q1.obj) =>
                                                                                    fun {J : Obj} => fun [x18 : Scale.Small G J] => fun {W : Obj.El J → q14.Wire} => fun (x : (j : Obj.El J) → Signal H (W j)) => @Expr.sum s (q21.port
                                                                                    (pi W)) J (@HFinset.univ J (q49 J)) (opack fun j => send H (single W j) (x j))) q90 :))

variable (hw : Legal W)
include hw

theorem pack_ext (x y : H.Signal (pi W))
    (e : ∀ j, H.send (eval W j) x = H.send (eval W j) y) :
    x = y := by
  apply sub_eq_zero.mp
  ext k t i
  rw [Expr.row_zero]
  apply H.route_faithful hw
  intro j
  have l : H.send (eval W j) (x-y) = 0 := by rw [send_sub,e,sub_self]
  simpa only [send,Expr.row_map,Expr.row_zero] using congrArg (fun z => Expr.row z k t i) l

variable {x : ∀ j, H.Signal (W j)} (hx : Legal x)
include hx

theorem rod (j) : H.rods x j = H.send (single W j) (x j) :=
  opack_apply (by exact fun I => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_send H J_1) (Plot.app (hw J_1) ‹Plot x_1›)) (legal_auto (pi W) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app
                    (Coherent.legal_single J_1) (legal_auto J J_1)) (plot_proof fun i => K.arity)) (hw J_1)) ‹Plot x_1›)) (Plot.app (hx J_1) ‹Plot x_1›)) j

theorem pack_eval (j) : H.send (eval W j) (H.pack x) = x j := by
  have := G.small_hFinite J
  unfold pack send
  have l : Legal (fun i => (H.route (eval W j)).map
    (H.rods x i)) := by unfold rods; exact fun I => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read
                          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Target) × Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Expr ρ.1.1.1.1.2 ρ.1.1.2) (fun ρ =>
                          (Alphabet.Expr.map ρ.1.2) ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Target) × Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2)
    (legal_auto (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Target) (fun ρ => Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (maps (H.port (pi W)) (H.port (W j))) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Target) (targets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
    (fixed Alphabet) Transfer.Prog.empty s) (H.port (pi W))) (H.port (W j))) (H.route (eval W j))) J_1) (Plot.app (legal_ieval_const (opack fun j => send H (single W j) (x j)) J_1) ‹Plot x_1›))
  rw [Expr.map_sum,Expr.sum_single _ _ j (HFinset.mem_univ _)]
  · rw [opack_apply l,H.rod hw hx]
    change H.send _ _ = _
    rw [← send_comp,Coherent.eval_single_self hw,H.send_id]
  · intro i n
    rw [opack_apply l,H.rod hw hx]
    change H.send _ _ = _
    rw [← send_comp,Coherent.eval_single_of_ne (Ne.symm n) hw,H.zero_send]

theorem pack_good (p : ∀ j, b.Good (x j)) : b.Good (H.pack x) :=
  b.good_sum _ _ (fun j => by rw [H.rod hw hx]; exact (p j).send _)

variable [o.q.Small J]

theorem pack_live (p : ∀ j, H.Live o (x j)) : H.Live o (H.pack x) :=
  Live.sum _ _ (fun j => by rw [H.rod hw hx]; exact (p j).send _)

theorem pack_silent (p : ∀ j, H.Live o (x j))
    (h : ∀ j, H.Silent o {see (H.eye (W j)) 0 (x j)}) :
    H.Silent o {see (H.eye (pi W)) 0 (H.pack x)} :=
  Silent.sum _ _
    (fun j => by rw [H.rod hw hx]; exact (p j).send _)
    (H.sense_eye _) (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                         have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                         have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                         exact Classical.byContradiction q6))
    (fun j => by rw [H.rod hw hx]; exact (h j).send _)
