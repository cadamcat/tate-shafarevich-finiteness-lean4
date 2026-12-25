-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Playhouse
public import OAI.NumberTheory.RankCircuits.Rectangle.Boot

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX

set_option synthInstance.maxSize 4096

section Relabel
variable {G : Scale} {K : Sig G} {P P' : NSA.Obj.{0}}
  {m : HFinset P} {m' : HFinset P'}
  [G.Light m] [G.Light m'] {d d' : G.R}

abbrev gaugeLike
    (g : QGauge G P m d K)
    (f : P' → P)
    (h : P'=P) (hf : ∀ x, f x = itransport P' P h x)
    (marks : ∀ x, x ∈ m' ↔ f x ∈ m)
    (e : d'=d) :
    QGauge G P' m' d' K where
  C := g.C
  H := g.H
  red p := g.red (f p)
  legal_red := by
    have : Legal f := by
      rw [funext hf]
      exact fun (I : Probe) =>
              plot_fun
                fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El P') (a : Plot x) =>
                Transfer.Prog.plot_read
                  ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2)
                  (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) =>
                    ρ.1.1.2)
                  (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) =>
                    cast (itransport._proof_1 ρ) ρ.2)
                  (Transfer.Prog.plot_push { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }
                    (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) => ρ.1.1.2)
                    (legal_auto
                      (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type)
                        (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 = ρ.2) (P' = P)
                        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
                          (GermKit.U.standard Type)
                          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type)
                            Transfer.Prog.empty P')
                          P)
                        h)
                      J)
                    ‹Plot x›)
    exact fun I =>
            plot_fun fun J r x a =>
              plot_fun fun J_1 r x_1 a =>
                Plot.app
                  (Plot.app (g.legal_red J_1)
                    (Plot.app (this J_1)
                      (Plot.app (Plot.asLegal ‹Plot x› J_1)
                        (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                  ‹Plot x_1›
  depth_nonneg := e.symm ▸ g.depth_nonneg
  free_red mp _ _ := by rw [e]; exact g.free_red ((marks _).mp mp) _
  red_off mp _ U := g.red_off (mt (marks _).mpr mp) U
  red_carries p := g.red_carries (f p)
  δ := g.δ
  δ_nonneg := g.δ_nonneg
  lip := g.lip
  lip_nonneg := g.lip_nonneg
  ht := g.ht
  ht_isWeight := g.ht_isWeight
  ht_change := g.ht_change
  ht_grade := by
    subst P' d'
    have : f = fun x => x := by
      rw [funext hf]
      funext x
      (suffices q0 : ∀ {P : Type} (capture : P = P) (x : P), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, P⟩, P⟩, capture⟩, x⟩) x = x from (by
          set_option backward.isDefEq.respectTransparency false in
          have q13 := @Eq.refl Obj P
          have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 P q2) => have q20 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q18 := (fun
            (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → q2 (q4.run (q6.run i))) (q8 : Rep q6.stage x q7) => have q10 := (@Transfer.Prog.models_assumeProof q6.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 = ρ.2)
            (P = P) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) P) rfl (fun i => ⟨⟨PUnit.unit, q2
            (q4.run (q6.run i))⟩, q2 (q4.run (q6.run i))⟩) (fun (q9 : ShelfModel.Sample) => q5 (q6.run q9)) (@Transfer.Prog.models_push _ _ _ _ _ P _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx _ _ _ P _ (Rep.reidx q3 q4) q6)) (@Rep.reidx _ _ _ P _ (Rep.reidx q3 q4) q6)) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P _ x _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
            (itransport._proof_2 _ _ rfl x) _ q11 :); have q14 := (Transfer.tr_eq _ _ (itransport P P q13 x) _ _ _ q12 q8 :); have q16 := (fun (q15 : ShelfModel.Sample) => q0 (q5 (q6.run q15)) (q7 q15) :); (Transfer.doneBase q6.stage _
            (Transfer.finish _ _ q14 q16) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q18 :) :); (Transfer.dischargeProof _ _ _ (id (@Eq.refl Obj P)) _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q20 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
          exact Transfer.doneClose _ _ q24); rename_i qc1 qc0; clear P m qc1 g m' qc0 f hf marks x; intro P capture x); rfl
    subst f
    have : m' = m := by
      (suffices q0 : ∀ {P : Type} {m' m : Finset P}, (∀ (x : P), x ∈ m' ↔ x ∈ m) → m' = m from (by
          set_option backward.isDefEq.respectTransparency false in
          have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 P q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i)))
            (q6 : Rep q4.stage m' q5) => have q28 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage m q8) => have q21 := (fun (q10 : NSA.Obj.El P) (q11 : Reidx q7.stage)
            (q12 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q11.run i)))) (q13 : Rep q11.stage q10 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q2 (q4.run (q7.run
            (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset P) _ m' _ (fun i => q5 (q7.run (q11.run i))) q14
            (Rep.reidx (Rep.reidx q6 q7) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) P _ q10 _ q12 q15 q13 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q16 :);
            have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset P) _ m _ (fun i => q8 (q11.run i)) q14 (Rep.reidx q9 q11) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) P _ q10 _ q12 q18 q13 :);
            have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q19 :); (Transfer.tr_iff _ _ _ _ q17 q20 :) :); have q22 := (@Transfer.tr_all q7.stage P (fun i => q2 (q4.run (q7.run i))) (fun x => x ∈ m' ↔ x ∈ m) (fun i x =>
            x ∈ q5 (q7.run i) ↔ x ∈ q8 i) (Rep.reidx (Rep.reidx q3 q4) q7) q21 :); have q27 := (fun (q23 : Reidx q7.stage) (q24 : ∀ (i : ShelfModel.Sample) (x : q2 (q4.run (q7.run (q23.run i)))), x ∈ q5 (q7.run (q23.run i)) ↔ x ∈ q8
            (q23.run i)) => have q26 := (Transfer.finish _ _ (@Transfer.tr_eq _ _ _ m' m _ _ (@Rep.reidx _ _ _ m' _ (Rep.reidx q6 q7) q23) (@Rep.reidx _ _ _ m q8 q9 q23)) (fun (q25 : ShelfModel.Sample) => q0 (q24 q25)) :);
            (Transfer.doneBase q23.stage _ q26 :) :); (Transfer.dischargeProof _ _ _ marks _ q22 q27 :) :); (Transfer.discharge _ _ (HFinset P) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P _ _
            (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ P q2 q3 q4))) q28 :) :); (Transfer.discharge _ _ (HFinset P) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ P _ q2
            (@Transfer.Prog.models_empty q1) q3)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :)
          exact Transfer.doneClose _ _ q34); rename_i qc1 qc0; clear P m qc1 g m' qc0 hf marks; intro P m' m marks)
      exact Finset.ext marks
    subst m'
    exact @g.ht_grade

end Relabel

namespace Playhouse
variable (z : Playhouse) (v : View)
open FQ

def label (p : HPrime) : (z.input v).P := Transfer.Prog.read ((_ : PUnit.{1}) × Nat.Primes) (fun ρ => Nat.Primes) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Nat.Primes) hPrimes Transfer.Prog.empty p) (Input.P
  (input z v)) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (fun (q4 : ShelfModel.Sample → Production) (q5 : Rep q1 z.p q4) => have q7 := (Transfer.Prog.models_push _
                                                 (fun ρ => Production) (fixed Production) _ ((showing z v).p) _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1
                                                 ((showing z v).p)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z v).f) _ (fun i => Production.frame (q4 i))
                                                 (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Nat.Primes) (fun ρ => ρ.2) _
                                                 (Input.P (input z v)) _ q6 q10 :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q14 :)
                                               exact Transfer.doneClose _ _ q16))

set_option allowUnsafeReducibility true
attribute [local reducible] FQ.Input.marks FQ.Input.D frameOf snapshot sceneOf

theorem label_mem (p : HPrime) :
    p ∈ (z.raw v).primes ↔ z.label v p ∈ (z.input v).marks := by
  (suffices q0 : ∀ (P : Production) (p : Nat.Primes), p ∈ P.primes ↔ p ∈ (Production.frame P).labels from (by
      set_option backward.isDefEq.respectTransparency false in
      let q20 := Input.P (input z v)
      have q37 := fun (q24 : ShelfModel.Stage) => have q35 := (fun (q25 : ShelfModel.Sample → Nat.Primes) (q26 : Rep q24 p q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q25
        (@Transfer.Prog.models_empty q24) q26 :); have q33 := (fun (q27 : ShelfModel.Sample → Production) (q28 : Rep q24 z.p q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z v).f) _ (fun i =>
        Production.frame (q27 i)) (@Transfer.Prog.models_empty q24) (@Transfer.Prog.rep_read q24 _ _ _ _ _ (frameOf._proof_1 ((showing z v).p)) _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ _ _ _ _ q27
        (@Transfer.Prog.models_empty q24) q28)) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q30 :); have q32 := (Transfer.Prog.fits _ (fun ρ => Nat.Primes) (fun ρ => ρ.2) _ q20 _ q29 q31 :);
        (Transfer.doneBase q24 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Production) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type Nat.Primes) q35 :)
      have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q47 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type Nat.Primes) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 z.p) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q10 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 (sceneOf z.p)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ ((raw z v).primes) _ (fun i => (q2
        (q4.run i)).primes) q8 q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((showing z v).p) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((showing z v).p)) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z v).f) _ (fun i => Production.frame (q2 (q4.run i)))
        (@Transfer.Prog.models_empty q4.stage) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i =>
        (Production.frame (q2 (q4.run i))).Label) (@Transfer.Prog.models_empty q4.stage) q19 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.marks._proof_1 (input z v)) _ q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) (HFinset q20) _ (Input.marks (input z v)) _ (fun i => (Production.frame (q2 (q4.run i))).labels) q21 q22 :); have q45 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q4.stage p q6) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q6 q13 q7 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q14 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q6 (@Transfer.Prog.models_empty q4.stage) q7 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q38 :); have q40 := (@Transfer.Prog.models_push q4.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q20) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q20) (Input.marks (input z v))) (label z v p) (fun i => ⟨⟨PUnit.unit, (Production.frame (q2 (q4.run i))).Label⟩, (Production.frame (q2 (q4.run i))).labels⟩) (fun i => q6 i) q23 q39 :);
        have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 (q2 (q4.run q42)) (q6 q42) :); have q44 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q15 q41) q43 :);
        (Transfer.doneBase q4.stage _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Nat.Primes) q45 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q49 :)
      exact Transfer.doneClose _ _ q51); clear p; intro P p); rfl

theorem D_eq : (z.input v).D = 2*(z.raw v).bar := by (suffices q0 : ∀ (P : Production), (Production.frame P).depth = Nat.cast (nat_lit 2) * P.bar from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         have q11 := @instMulHy._proof_1 ℝ Real.instMul 2 ((raw z v).bar)
                                                         have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q22 := (fun (q4 : Reidx q1)
                                                           (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((showing z v).p) _ (fun i =>
                                                           q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((showing z v).p)) _ q6 :);
                                                           have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z v).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q7 :);
                                                           have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.D._proof_1 (input z v)) _ q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2)
                                                           (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ (Nat.cast 2)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _
                                                           (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q13 :);
                                                           have q15 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q14 :);
                                                           have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 (sceneOf z.p)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((raw z v).bar) _
                                                           (fun i => (q2 (q4.run i)).bar) q12 q16 :); have q18 := (Transfer.tr_eq _ _ _ _ _ _ q9 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q17) :); have q20 := (fun (q19 : ShelfModel.Sample) =>
                                                           q0 (q2 (q4.run q19)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q18 q20) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q22 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q24 :)
                                                         exact Transfer.doneClose _ _ q26); intro P); rfl

theorem depth_eq :
    (z.raw v).G.res (z.input v).D = 2*(z.raw v).B := by
  rw [z.D_eq]
  unfold Params.B
  rw [Scale.res_mul, Scale.res_ofNat] <;> (first
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := (raw z v).G
                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                              let q7 := ScaleSeq.Q 300000000
                                              have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@ScaleSeq.Q_large _))
                                                (Tropic.Step.of_zero q6 q7 true q4)
                                              let q10 := Tropic.Step.one q6
                                              have q11 := Tropic.Step.cmp_link q6 (Scale.v (raw z v).r) q7 q10 (@And.right _ _ (@ScaleSeq.QS_cmp _)) q9
                                              have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q10) fun h => 2 }) 1 2 7 rfl rfl
                                              have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q10) fun h => 2 }) 0 q10 7 rfl rfl
                                              have q15 := Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ (Tropic.Op.castRow q6 2)
                                              have q16 := Tropic.Lin.ofZero q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q10) fun h => 2 }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 7 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)))) (Tropic.Lin.rzNeg _ _ _ q15)
                                              have q18 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2)
                                              have q20 := fun (q12 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) 2 q10) => have q17 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q12) 2 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q17) 0
                                                                                                          (@Tropic.checked q6 _ _ 7 rfl rfl) q18 :)
                                              have q22 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q10) fun h => 2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                              have q24 := fun (q1 : ¬Scale.Mod q2 2) => have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (Classical.byContradiction q20) (Tropic.Step.cmp_z q6 (Scale.v q2) 2 q10 q1) (Tropic.Mag.twoMark q6
                                                (Scale.v q2)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q13 q1 q11 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                              exact Classical.byContradiction q24)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := (raw z v).toSettings
                                              have q3 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (ScaleSeq.Q 200000000) (ScaleSeq.Q 300000000) (Tropic.Step.one q5)) (@Iff.refl _) (ScaleSeq.Q_gap q3)
                                              have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.r) (ScaleSeq.Q 300000000) (Tropic.Step.one q5) (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                              have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                                   (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q2.bar)) }) 2
                                                (Tropic.Step.cost q5 (Scale.v q2.h)) 7 rfl rfl
                                              have q9 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                                              have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                                              have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                              let q12 := Tropic.Step.two q5
                                              have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                                    (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q2.bar)) }) 1
                                                (Scale.v q2.h) 7 rfl rfl
                                              have q14 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                                              have q15 := Tropic.Mag.weak _ _ _ q12 _ _ q13 _ _ q8 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q11) q14
                                              have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q15
                                              have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q16
                                              have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                (@Settings.on_h q2))) q7 _ q17 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                              have q19 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q2))
                                              have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                                    (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q2.bar)) }) 3
                                                (Scale.v q2.G) 7 rfl rfl
                                              have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                                    (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q2.bar)) }) 4
                                                (Tropic.Step.cost q5 (Scale.v q2.G)) 7 rfl rfl
                                              have q22 := Tropic.Mag.weak _ _ _ q12 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q5 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q19) q14
                                              have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q9)) _ q22
                                              have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q23
                                              have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                                    (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q2.bar)) }) 0
                                                (Tropic.Step.one q5) 7 rfl rfl
                                              have q26 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                              have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                                 (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q2.bar)) })
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                              have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q20 q26 q7 _ q24 q27
                                              have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q2.bar (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                              have q30 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) _ _ q25 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Mag.leftMark q5 _ _ _
                                                (Tropic.Mag.leftMark _ _ _ _ q9))
                                              have q33 := fun (q1 : ¬Scale.Mod q2.G q2.bar) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) q1 q7 _ q30 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                                                have q32 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q28) q31 :); (Tropic.Mag.finish _ _ q32 :)
                                              exact Classical.byContradiction q33))

instance fin : HFinite z.sound.L := z.sound.fin
instance ne : Nonempty z.sound.L := z.sound.nonempty
instance test : Testable z.sound.L := z.sound.test_L

instance light_r : StageSize.R.Light z.sound.primes := (z.raw .mid).r_small
instance light_u : StageSize.U.Light z.sound.primes := (z.raw .mid).small

instance primes_light : (z.raw v).G.Light (z.raw v).primes := (z.raw v).g_small

instance marks_light : (z.input v).G.Light (z.input v).marks := (z.input v).marks_light

instance : (z.showing .high).Airy := z.airy _
instance : (z.input .high).G.Light (z.input .high).marks := z.marks_light _
instance : (z.raw .high).G.Light (z.raw .high).primes := z.primes_light _
instance : (z.showing .mid).Airy := z.airy _
instance : (z.input .mid).G.Light (z.input .mid).marks := z.marks_light _
instance : (z.raw .mid).G.Light (z.raw .mid).primes := z.primes_light _

instance : StageSize.floorG.Light z.sound.primes := z.finish.g_small

abbrev gauge :
    QGauge (z.raw v).G hPrimes (z.raw v).primes (2*(z.raw v).B) (z.input v).sig :=
  gaugeLike (z.fuel v).toQGauge (z.label v) (by (suffices q0 : ∀ (P : Production), Nat.Primes = (Production.frame P).Label from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q14 := (fun (q4 : Reidx q1)
                                                      (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((showing z v).p) _ (fun i => q2
                                                      (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((showing z v).p)) _ q6 :);
                                                      have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z v).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q7 :);
                                                      have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q8 :); have q10 := (Transfer.tr_eq _ _ _ (Input.P (input z v)) _ _ (@Transfer.tr_std q4.stage Type Nat.Primes) q9 :);
                                                      have q12 := (fun (q11 : ShelfModel.Sample) => q0 (q2 (q4.run q11)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q10 q12) :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                      (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q16 :)
                                                    exact Transfer.doneClose _ _ q18); intro P); rfl) (by (suffices q0 : ∀ (P : Production), ∀ (capture : Nat.Primes = (Production.frame P).Label), ∀ (x : Nat.Primes), @Eq ((Production.frame P).Label) x (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Nat.Primes⟩, (Production.frame P).Label⟩, capture⟩, x⟩) x) from (by
                                                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                                                              let q11 := (showing z v).p
                                                                                                              let q16 := Input.P (input z v)
                                                                                                              have q19 := fun (q18 : ShelfModel.Sample) => @Eq.refl Type Nat.Primes
                                                                                                              have q25 := fun (q6 : ShelfModel.Stage) => have q23 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) =>
                                                                                                                have q21 := (fun (q9 : Reidx q6) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7 (q9.run i)) =>
                                                                                                                have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q11 _ (fun i => q7 (q9.run i))
                                                                                                                (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q8 q9) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                (frameOf._proof_1 q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z v).f) _
                                                                                                                (fun i => Production.frame (q7 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q13 :);
                                                                                                                have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q14 :); have q17 := (Transfer.tr_eq _ _ _ q16 _ _
                                                                                                                (@Transfer.tr_std q9.stage Type Nat.Primes) q15 :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q17 q19) :) :);
                                                                                                                (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q8 q8) q21 :) :);
                                                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q23 :)
                                                                                                              have q62 := Transfer.doneClose _ _ q25
                                                                                                              have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) =>
                                                                                                                have q70 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
                                                                                                                have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z v).f) _ (fun i => Production.frame (q2
                                                                                                                (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 q11) _
                                                                                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q11 _ _ (@Transfer.Prog.models_empty q4.stage)
                                                                                                                (@Rep.reidx q1 _ _ z.p q2 q3 q4))) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q26 :);
                                                                                                                have q28 := (Transfer.tr_eq _ _ _ q16 _ _ (@Transfer.tr_std q4.stage Type Nat.Primes) q27 :); have q68 := (fun
                                                                                                                (q29 : Reidx q4.stage) (q30 : ∀ (i : ShelfModel.Sample), Nat.Primes = (Production.frame (q2 (q4.run (q29.run i)))).Label) =>
                                                                                                                have q64 := (fun (q31 : NSA.Obj.El hPrimes) (q32 : Reidx q29.stage) (q33 : ShelfModel.Sample → Nat.Primes)
                                                                                                                (q34 : Rep q32.stage q31 q33) => have q48 := (fun (q35 : ShelfModel.Stage) => have q46 := (fun
                                                                                                                (q36 : ShelfModel.Sample → Nat.Primes) (q37 : Rep q35 q31 q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                Nat.Primes) hPrimes _ q31 _ q36 (@Transfer.Prog.models_empty q35) q37 :); have q44 := (fun
                                                                                                                (q38 : ShelfModel.Sample → Production) (q39 : Rep q35 z.p q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                                                                (fixed Frame) _ ((input z v).f) _ (fun i => Production.frame (q38 i)) (@Transfer.Prog.models_empty q35)
                                                                                                                (@Transfer.Prog.rep_read q35 _ _ _ _ _ (frameOf._proof_1 q11) _ (@Transfer.Prog.models_push q35 (PUnit.{1}) _ _ _ q11 _ q38
                                                                                                                (@Transfer.Prog.models_empty q35) q39)) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q41 :);
                                                                                                                have q43 := (Transfer.Prog.fits _ (fun ρ => Nat.Primes) (fun ρ => ρ.2) _ q16 _ q40 q42 :); (Transfer.doneBase q35 _ q43 :) :);
                                                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 2) Production) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                                (@Transfer.tr_std q35 Type Nat.Primes) q46 :) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                Nat.Primes) hPrimes _ q31 _ q33 (@Transfer.Prog.models_empty q32.stage) q34 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                                (Transfer.doneClose _ _ q48) _ q49 :); have q51 := (itransport._proof_2 _ _ (Transfer.doneClose _ _ q25) q31 :);
                                                                                                                have q53 := (fun (q52 : ShelfModel.Sample) => q30 (q32.run q52) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                                                (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q32.stage)
                                                                                                                (@Transfer.tr_std q32.stage Type Nat.Primes) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                                                                                (fixed Production) _ q11 _ (fun i => q2 (q4.run (q29.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx
                                                                                                                (Rep.reidx (Rep.reidx q3 q4) q29) q32) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q11) _ q55 :);
                                                                                                                have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z v).f) _ (fun i => Production.frame (q2
                                                                                                                (q4.run (q29.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q56 :); have q58 := (Transfer.Prog.rep_readType _
                                                                                                                (fun ρ => ρ.2.Label) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _
                                                                                                                (fun i => (Production.frame (q2 (q4.run (q29.run (q32.run i))))).Label) q54 q58 :);
                                                                                                                have q60 := (@Transfer.Prog.models_assumeProof q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 = ρ.2) _
                                                                                                                (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                                Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q16) (Transfer.doneClose _ _ q25) (fun i =>
                                                                                                                ⟨⟨PUnit.unit, Nat.Primes⟩, (Production.frame (q2 (q4.run (q29.run (q32.run i))))).Label⟩) q53 q59 :);
                                                                                                                have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) hPrimes _ q31 _ q33 q60 q34 :); (Transfer.tr_eq _ (fun i =>
                                                                                                                (Production.frame (q2 (q4.run (q29.run (q32.run i))))).Label) (label z v q31) (itransport hPrimes q16 q62 q31) _ _ q50
                                                                                                                (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q61) :) :); have q65 := (@Transfer.tr_all q29.stage hPrimes (fun i => Nat.Primes)
                                                                                                                (fun x => label z v x = itransport hPrimes q16 q62 x) (fun i x => x = cast (itransport._proof_1
                                                                                                                ⟨⟨⟨⟨PUnit.unit, Nat.Primes⟩, (Production.frame (q2 (q4.run (q29.run i)))).Label⟩, q30 i⟩, x⟩) x)
                                                                                                                (@Transfer.tr_std q29.stage Type Nat.Primes) q64 :); have q67 := (Transfer.finish _ _ q65 (fun (q66 : ShelfModel.Sample) => q0 _
                                                                                                                (q30 q66)) :); (Transfer.doneBase q29.stage _ q67 :) :); (Transfer.dischargeProof _ _ _ (id
                                                                                                                (Transfer.doneClose _ _ q25)) _ q28 q68 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                                                                                (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q70 :) :);
                                                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q72 :)
                                                                                                              exact Transfer.doneClose _ _ q74); intro P capture); intro; rfl)
    (z.label_mem v) (z.depth_eq v).symm

abbrev pairing :
    Low.Pairing (z.gauge v).C (z.gauge v).H (@(z.gauge v).red) (@(z.gauge v).ht) where
  cold := (z.fuel v).compiler.cold
  hot := (z.fuel v).compiler.hot
  price := (z.fuel v).compiler.price
  reduce := by
    intro I P d a g p U ig la lp fast
    exact (z.fuel v).compiler.reduce g (z.label v ∘ p) ig la (by unfold Function.comp; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × Nat.Primes) (fun ρ => Nat.Primes) (fun ρ => ρ.2)
                                                                   (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Nat.Primes) (legal_auto Transfer.Prog.empty J) (Plot.app (lp J) ‹Plot x›))) fast

-- Test inference and automation after unpacking.
example : HFinite (z.raw v).L := inferInstance
example : Testable (z.raw v).L := inferInstance
example : (z.raw v).r.Light (z.raw v).primes := inferInstance
example : Testable (z.input v).loc := inferInstance
example : (z.showing v).Airy := inferInstance
example : (z.gauge v).H.Rolls := inferInstance
example : Legal (@(z.gauge v).red) := by exact fun I => (gauge z v).legal_red I

example : (ScaleSeq.EjS 50).Light z.sound.primes := inferInstance
example : (z.raw .high).G.Light (z.raw .high).primes := inferInstance
example : (z.input .high).G.Light (z.input .high).marks := inferInstance
example : (z.showing .high).Airy := inferInstance
example : (z.gauge .high).H.Rolls := inferInstance
example : Legal (@(z.gauge .high).red) := by exact fun I => (gauge z View.high).legal_red I

theorem δ : (z.gauge v).δ = v.level.res ((ScaleSeq.Ej 15)⁻¹) := by
  change (z.fuel v).δ = (z.input v).G.res _
  rw [(z.fuel v).δ_eq, (z.input v).d_eq, (z.coin v).1]

theorem lip : (z.gauge v).lip = v.level.res (ScaleSeq.Ej 16) := by
  change (z.fuel v).lip = (z.input v).G.res _
  rw [(z.fuel v).lip_eq, (z.coin v).2]

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
