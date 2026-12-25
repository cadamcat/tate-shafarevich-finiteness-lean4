-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.Tally
public import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
Convex combinations with three weights, for activation networks.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally

/-- Index of the inputs to an averaging step. -/
inductive Pin | a | b | c
deriving DecidableEq, Inhabited

instance : Law Pin (internalSpace Dyn.{0}) := Law.pull std
instance : AllLegal Pin := ⟨fun p => legal_all (std p)⟩

def Pin.hyp (p : Pin) : Hy Pin := std p

theorem legal_std_pin : Legal Pin.hyp := legal_fun fun _ _ h => h

theorem legal_eq_pin : Legal (fun p q : Pin => p = q) := by
  have : Legal (fun p q : Pin => p.hyp = q.hyp) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto (fixed Pin) J_1)) (Plot.app (legal_std_pin J_1)
                                                        (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (legal_std_pin J_1) a_1)
  simpa only [Pin.hyp,std_inj] using this

variable {α : Type*} {S : Space} [Law α S]

def triple (x y z : α) : Pin → α
  | .a => x
  | .b => y
  | .c => z

attribute [simp] triple

theorem legal_triple : Legal (triple (α := α)) := by
  rw [show triple (α:=α) = fun x y z p => if p = .a then x else if p = .b then y else z from by
    funext x y z p; cases p <;> rfl]
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a_1 =>
              plot_fun fun J_2 r_1 x_2 a_2 =>
                plot_fun fun J_3 r_2 x_3 a_3 =>
                  plot_ite (Plot.app (Plot.app (legal_eq_pin J_3) a_3) (legal_auto Pin.a J_3))
                    (Plot.app (Plot.asLegal a J_3)
                      (Plot.app (legal_ieval_const r J_3)
                        (Plot.app (legal_ieval_const r_1 J_3)
                          (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                    (plot_ite (Plot.app (Plot.app (legal_eq_pin J_3) a_3) (legal_auto Pin.b J_3))
                      (Plot.app (Plot.asLegal a_1 J_3)
                        (Plot.app (legal_ieval_const r_1 J_3)
                          (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))
                      (Plot.app (Plot.asLegal a_2 J_3)
                        (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))

instance [AllLegal α] : AllLegal (Pin → α) := by
  constructor; intro f
  rw [show f = triple (f .a) (f .b) (f .c) from funext (fun p => by cases p <;> rfl)]
  exact fun I =>
          Plot.app (Plot.app (Plot.app (legal_triple I) (legal_auto (f Pin.a) I)) (legal_auto (f Pin.b) I))
            (legal_auto (f Pin.c) I)

/-- Standard data type (type checked with constraints). -/
structure Distribution where
  a : ℝ
  b : ℝ
  c : ℝ
  spec : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1

def Distribution.avg (w : Distribution) (x y z : ℝ) := w.a*x + w.b*y + w.c*z

abbrev Weights := Hy Distribution

namespace Weights

def a (w : Weights) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Distribution) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).a) (Transfer.Prog.push PUnit.{1} (fun ρ => Distribution) (fixed Distribution) Transfer.Prog.empty w) (fixed ℝ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Distribution) (q3 : Rep q1 w q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Distribution)
                                   (fixed Distribution) _ w _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                   (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Distribution) q6 :)
                                 exact Transfer.doneClose _ _ q8))
def b (w : Weights) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Distribution) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).b) (Transfer.Prog.push PUnit.{1} (fun ρ => Distribution) (fixed Distribution) Transfer.Prog.empty w) (fixed ℝ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Distribution) (q3 : Rep q1 w q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Distribution)
                                   (fixed Distribution) _ w _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                   (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Distribution) q6 :)
                                 exact Transfer.doneClose _ _ q8))
def c (w : Weights) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Distribution) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).c) (Transfer.Prog.push PUnit.{1} (fun ρ => Distribution) (fixed Distribution) Transfer.Prog.empty w) (fixed ℝ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Distribution) (q3 : Rep q1 w q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Distribution)
                                   (fixed Distribution) _ w _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.c) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                   (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Distribution) q6 :)
                                 exact Transfer.doneClose _ _ q8))

def make (a b c : ℝˢ) (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1) : Weights :=
  Transfer.Prog.read { ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% (delta% ρ.1).1).2) ∧ OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% ρ.1).2) ∧ OfNat.ofNat
                         (nat_lit 0) ≤ (delta% ρ.2) ∧ (delta% (delta% (delta% ρ.1).1).2) + (delta% (delta% ρ.1).2) + (delta% ρ.2) = OfNat.ofNat (nat_lit 1) } (fun
    (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% (delta% ρ.1).1).2) ∧ OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% ρ.1).2) ∧ OfNat.ofNat
             (nat_lit 0) ≤ (delta% ρ.2) ∧ (delta% (delta% (delta% ρ.1).1).2) + (delta% (delta% ρ.1).2) + (delta% ρ.2) = OfNat.ofNat (nat_lit 1) }) => Distribution) (fun
    (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% (delta% ρ.1).1).2) ∧ OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% ρ.1).2) ∧ OfNat.ofNat
             (nat_lit 0) ≤ (delta% ρ.2) ∧ (delta% (delta% (delta% ρ.1).1).2) + (delta% (delta% ρ.1).2) + (delta% ρ.2) = OfNat.ofNat (nat_lit 1) }) => {
     a := (delta% (delta% (delta% (delta% ρ.1).1).1).2), b := (delta% (delta% (delta% ρ.1).1).2), c := (delta% (delta% ρ.1).2), spec := ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ =>
         0 ≤ ρ.1.1.2 ∧ 0 ≤ ρ.1.2 ∧ 0 ≤ ρ.2 ∧ ρ.1.1.2 + ρ.1.2 + ρ.2 = 1) hpb0))) : ∀ (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% (delta% ρ.1).1).2) ∧ OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% ρ.1).2) ∧ OfNat.ofNat (nat_lit 0) ≤ (delta% ρ.2) ∧ (delta% (delta% (delta% ρ.1).1).2) + (delta% (delta% ρ.1).2) + (delta% ρ.2) = OfNat.ofNat (nat_lit 1) }), OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% (delta% (delta% ρ.1).1).1).2) ∧ OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% (delta% ρ.1).1).2) ∧ OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% ρ.1).2) ∧ (delta% (delta% (delta% (delta% ρ.1).1).1).2) + (delta% (delta% (delta% ρ.1).1).2) + (delta% (delta% ρ.1).2) = OfNat.ofNat (nat_lit 1)) ρ }) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) => OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% (delta% ρ.1).1).2) ∧ OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% ρ.1).2) ∧ OfNat.ofNat (nat_lit 0) ≤ (delta% ρ.2) ∧ (delta% (delta% (delta% ρ.1).1).2) + (delta% (delta% ρ.1).2) + (delta% ρ.2) = OfNat.ofNat (nat_lit 1)) (OfNat.ofNat (nat_lit 0) ≤ a ∧ OfNat.ofNat (nat_lit 0) ≤ b ∧ OfNat.ofNat (nat_lit 0) ≤ c ∧ a + b + c = OfNat.ofNat (nat_lit 1)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty a) b) c) h) (fixed Distribution) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := fixed ℝ
       have q39 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q37 := (fun (q2 : ShelfModel.Sample → ℝ)
         (q3 : Rep q1 a q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 q9 q3 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
         ℝ) q4 _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q35 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 b q5) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q5 q12 q6 :);
         have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd a b) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a + b) _ (fun i => q2 i + q5 i) (@Transfer.Prog.models_empty q1) q14 :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q5 q9 q6 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q33 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 c q7) =>
         have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ c _ q7 q15 q8 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (a + b) c) _ q16 :); have q18 := (Transfer.tr_eq _ _ _ _ _ _ q17
         (@Transfer.tr_std q1 ℝ 1) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ c _ q7 q9 q8 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q23 := (Transfer.tr_and _ _ _ _ q22
         (Transfer.tr_and _ _ _ _ q20 q18) :); have q31 := (fun (q24 : Reidx q1) (q25 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q24.run i) ∧ 0 ≤ q5 (q24.run i) ∧ 0 ≤ q7 (q24.run i) ∧ q2 (q24.run i) + q5 (q24.run i) + q7 (q24.run i) = 1) =>
         have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q3 q24) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q5
         (q24.run i)) q26 (Rep.reidx q6 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ c _ (fun i => q7 (q24.run i)) q27 (Rep.reidx q8 q24) :); have q29 := (@Transfer.Prog.models_assumeProof q24.stage
         ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ => 0 ≤ ρ.1.1.2 ∧ 0 ≤ ρ.1.2 ∧ 0 ≤ ρ.2 ∧ ρ.1.1.2 + ρ.1.2 + ρ.2 = 1) (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) q4
         (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty a) b) c) h (fun i => ⟨⟨⟨PUnit.unit, q2 (q24.run i)⟩, q5 (q24.run i)⟩, q7 (q24.run i)⟩) q25 q28 :);
         have q30 := (Transfer.Prog.fits _ (fun ρ => Distribution) (fun ρ => { a := ρ.1.1.1.2, b := ρ.1.1.2, c := ρ.1.2, spec := ρ.2 }) _ (fixed Distribution) _ q29 (@Transfer.tr_std q24.stage Type Distribution) :);
         (Transfer.doneBase q24.stage _ q30 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_and _ _ _ _ q11 q23) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℝ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q37 :)
       exact Transfer.doneClose _ _ q39))

@[simp] theorem a_make (x y z : ℝˢ) (h) : (make x y z h).a = x := by (suffices q0 : ∀ (x5 : ℝ), ∀ (x6 : ℝ), ∀ (x7 : ℝ), ∀ (x8 : 0 ≤ x5 ∧ 0 ≤ x6 ∧ 0 ≤ x7 ∧ x5 + x6 + x7 = 1), @Eq ℝ (@Distribution.a
                                                                        ({ a := x5, b := x6, c := x7, spec := make._proof_1 ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩ })) x5 from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         let q4 := fixed ℝ
                                                                         let q29 := make x y z h
                                                                         have q34 := fun (q26 : ShelfModel.Stage) => have q32 := (fun (q27 : ShelfModel.Sample → Distribution) (q28 : Rep q26 q29 q27) =>
                                                                           have q30 := (Transfer.Prog.models_push _ (fun ρ => Distribution) (fixed Distribution) _ q29 _ q27 (@Transfer.Prog.models_empty q26) q28 :);
                                                                           have q31 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ q4 _ q30 (@Transfer.tr_std q26 Type ℝ) :); (Transfer.doneBase q26 _ q31 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Distribution) q32 :)
                                                                         let q59 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q4
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty x) y) z
                                                                         have q70 := fun (q35 : ShelfModel.Stage) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q35)
                                                                           (@Transfer.tr_std q35 ℝ 0) :); have q68 := (fun (q36 : ShelfModel.Sample → ℝ) (q37 : Rep q35 x q36) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ x _ q36 q42 q37 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q66 := (fun (q38 : ShelfModel.Sample → ℝ)
                                                                           (q39 : Rep q35 y q38) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x + y) _ (fun i => q36 i + q38 i) (@Transfer.Prog.models_empty q35)
                                                                           (@Transfer.Prog.rep_read q35 _ _ _ _ q4 (@instAddHy._proof_1 ℝ Real.instAdd x y) _ (@Transfer.Prog.models_push q35 _ _ q4 _ y _ q38 (@Transfer.Prog.models_push q35
                                                                           (PUnit.{1}) _ q4 _ x _ q36 (@Transfer.Prog.models_empty q35) q37) q39)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ q38 q42 q39 :);
                                                                           have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q64 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q35 z q40) =>
                                                                           have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ q40 q45 q41 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd
                                                                           (x + y) z) _ q46 :); have q48 := (Transfer.tr_eq _ _ _ _ _ _ q47 (@Transfer.tr_std q35 ℝ 1) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ z _ q40 q42 q41 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :); have q53 := (Transfer.tr_and _ _ _ _ q52
                                                                           (Transfer.tr_and _ _ _ _ q50 q48) :); have q62 := (fun (q54 : Reidx q35) (q55 : ∀ (i : ShelfModel.Sample), 0 ≤ q36 (q54.run i) ∧ 0 ≤ q38 (q54.run i) ∧ 0 ≤ q40
                                                                           (q54.run i) ∧ q36 (q54.run i) + q38 (q54.run i) + q40 (q54.run i) = 1) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q36 (q54.run i))
                                                                           (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q37 q54) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ (fun i => q38 (q54.run i)) q56
                                                                           (Rep.reidx q39 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ (fun i => q40 (q54.run i)) q57 (Rep.reidx q41 q54) :);
                                                                           have q60 := (@Transfer.Prog.models_assumeProof q54.stage ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ =>
                                                                           0 ≤ ρ.1.1.2 ∧ 0 ≤ ρ.1.2 ∧ 0 ≤ ρ.2 ∧ ρ.1.1.2 + ρ.1.2 + ρ.2 = 1) (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1) q59 h (fun i => ⟨⟨⟨PUnit.unit, q36 (q54.run i)⟩, q38
                                                                           (q54.run i)⟩, q40 (q54.run i)⟩) q55 q58 :); have q61 := (Transfer.Prog.fits _ (fun ρ => Distribution) (fun ρ =>
                                                                           { a := ρ.1.1.1.2, b := ρ.1.1.2, c := ρ.1.2, spec := ρ.2 }) _ (fixed Distribution) _ q60 (@Transfer.tr_std q54.stage Type Distribution) :);
                                                                           (Transfer.doneBase q54.stage _ q61 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_and _ _ _ _ q44 q53) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                           (@Transfer.tr_std q35 Type ℝ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q66 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q68 :)
                                                                         have q90 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                                           (@Transfer.tr_std q1 ℝ 0) :); have q88 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ x _ q2 q9 q3 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q86 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 y q5) => have q13 := (Transfer.Prog.models_push _
                                                                           (fun ρ => ℝ) q4 _ y _ q5 q12 q6 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x y) _ q13 :);
                                                                           have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x + y) _ (fun i => q2 i + q5 i) (@Transfer.Prog.models_empty q1) q14 :);
                                                                           have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ q5 q9 q6 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :);
                                                                           have q84 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 z q7) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ q7 q15 q8 :);
                                                                           have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (x + y) z) _ q16 :); have q18 := (Transfer.tr_eq _ _ _ _ _ _ q17
                                                                           (@Transfer.tr_std q1 ℝ 1) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ q7 q9 q8 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                           ρ.1.2 ≤ ρ.2) _ _ q19 :); have q23 := (Transfer.tr_and _ _ _ _ q22 (Transfer.tr_and _ _ _ _ q20 q18) :); have q82 := (fun (q24 : Reidx q1)
                                                                           (q25 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q24.run i) ∧ 0 ≤ q5 (q24.run i) ∧ 0 ≤ q7 (q24.run i) ∧ q2 (q24.run i) + q5 (q24.run i) + q7 (q24.run i) = 1) =>
                                                                           have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q2 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q3 q24) :);
                                                                           have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ (fun i => q5 (q24.run i)) q71 (Rep.reidx q6 q24) :); have q73 := (Transfer.Prog.models_push _
                                                                           (fun ρ => ℝ) q4 _ z _ (fun i => q7 (q24.run i)) q72 (Rep.reidx q8 q24) :); have q74 := (@Transfer.Prog.models_assumeProof q24.stage
                                                                           ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ => 0 ≤ ρ.1.1.2 ∧ 0 ≤ ρ.1.2 ∧ 0 ≤ ρ.2 ∧ ρ.1.1.2 + ρ.1.2 + ρ.2 = 1) (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1) q59 h
                                                                           (fun i => ⟨⟨⟨PUnit.unit, q2 (q24.run i)⟩, q5 (q24.run i)⟩, q7 (q24.run i)⟩) q25 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (Transfer.doneClose _ _ q70) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Distribution) (fixed Distribution) _ q29 _ (fun (i : ShelfModel.Sample) =>
                                                                           @Distribution.mk (q2 (q24.run i)) (q5 (q24.run i)) (q7 (q24.run i)) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                           (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun
                                                                           (ρ : PUnit.{1}) => Real) => Real) => Real) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                           Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => Real) => And
                                                                           (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.1.2) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0)
                                                                           (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (@Eq Real
                                                                           (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ρ.1.1.2 ρ.1.2) ρ.2) (@OfNat.ofNat Real (nat_lit 1)
                                                                           (@One.toOfNat1 Real Real.instOne)))))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) =>
                                                                           Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => Real) (@Sigma.mk
                                                                           (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                           Real) PUnit.unit (q2 (@Reidx.run q1 q24 i))) (q5 (@Reidx.run q1 q24 i))) (q7 (@Reidx.run q1 q24 i))) (q25 i)).2)) (@Transfer.Prog.models_empty q24.stage) q75 :);
                                                                           have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q76 :); have q78 := (Transfer.tr_eq _ _ (a q29) _ _ _ q77 (Rep.reidx q3 q24) :);
                                                                           have q80 := (fun (q79 : ShelfModel.Sample) => q0 _ _ _ (q25 q79) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q78 q80) :) :);
                                                                           (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_and _ _ _ _ q11 q23) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q84 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q88 :)
                                                                         exact Transfer.doneClose _ _ q90); clear x y z h; intro x y z h); rfl
@[simp] theorem b_make (x y z : ℝˢ) (h) : (make x y z h).b = y := by (suffices q0 : ∀ (x5 : ℝ), ∀ (x6 : ℝ), ∀ (x7 : ℝ), ∀ (x8 : 0 ≤ x5 ∧ 0 ≤ x6 ∧ 0 ≤ x7 ∧ x5 + x6 + x7 = 1), @Eq ℝ (@Distribution.b
                                                                        ({ a := x5, b := x6, c := x7, spec := make._proof_1 ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩ })) x6 from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         let q4 := fixed ℝ
                                                                         let q29 := make x y z h
                                                                         have q34 := fun (q26 : ShelfModel.Stage) => have q32 := (fun (q27 : ShelfModel.Sample → Distribution) (q28 : Rep q26 q29 q27) =>
                                                                           have q30 := (Transfer.Prog.models_push _ (fun ρ => Distribution) (fixed Distribution) _ q29 _ q27 (@Transfer.Prog.models_empty q26) q28 :);
                                                                           have q31 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ q4 _ q30 (@Transfer.tr_std q26 Type ℝ) :); (Transfer.doneBase q26 _ q31 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Distribution) q32 :)
                                                                         let q59 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q4
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty x) y) z
                                                                         have q70 := fun (q35 : ShelfModel.Stage) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q35)
                                                                           (@Transfer.tr_std q35 ℝ 0) :); have q68 := (fun (q36 : ShelfModel.Sample → ℝ) (q37 : Rep q35 x q36) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ x _ q36 q42 q37 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q66 := (fun (q38 : ShelfModel.Sample → ℝ)
                                                                           (q39 : Rep q35 y q38) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x + y) _ (fun i => q36 i + q38 i) (@Transfer.Prog.models_empty q35)
                                                                           (@Transfer.Prog.rep_read q35 _ _ _ _ q4 (@instAddHy._proof_1 ℝ Real.instAdd x y) _ (@Transfer.Prog.models_push q35 _ _ q4 _ y _ q38 (@Transfer.Prog.models_push q35
                                                                           (PUnit.{1}) _ q4 _ x _ q36 (@Transfer.Prog.models_empty q35) q37) q39)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ q38 q42 q39 :);
                                                                           have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q64 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q35 z q40) =>
                                                                           have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ q40 q45 q41 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd
                                                                           (x + y) z) _ q46 :); have q48 := (Transfer.tr_eq _ _ _ _ _ _ q47 (@Transfer.tr_std q35 ℝ 1) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ z _ q40 q42 q41 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :); have q53 := (Transfer.tr_and _ _ _ _ q52
                                                                           (Transfer.tr_and _ _ _ _ q50 q48) :); have q62 := (fun (q54 : Reidx q35) (q55 : ∀ (i : ShelfModel.Sample), 0 ≤ q36 (q54.run i) ∧ 0 ≤ q38 (q54.run i) ∧ 0 ≤ q40
                                                                           (q54.run i) ∧ q36 (q54.run i) + q38 (q54.run i) + q40 (q54.run i) = 1) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q36 (q54.run i))
                                                                           (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q37 q54) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ (fun i => q38 (q54.run i)) q56
                                                                           (Rep.reidx q39 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ (fun i => q40 (q54.run i)) q57 (Rep.reidx q41 q54) :);
                                                                           have q60 := (@Transfer.Prog.models_assumeProof q54.stage ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ =>
                                                                           0 ≤ ρ.1.1.2 ∧ 0 ≤ ρ.1.2 ∧ 0 ≤ ρ.2 ∧ ρ.1.1.2 + ρ.1.2 + ρ.2 = 1) (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1) q59 h (fun i => ⟨⟨⟨PUnit.unit, q36 (q54.run i)⟩, q38
                                                                           (q54.run i)⟩, q40 (q54.run i)⟩) q55 q58 :); have q61 := (Transfer.Prog.fits _ (fun ρ => Distribution) (fun ρ =>
                                                                           { a := ρ.1.1.1.2, b := ρ.1.1.2, c := ρ.1.2, spec := ρ.2 }) _ (fixed Distribution) _ q60 (@Transfer.tr_std q54.stage Type Distribution) :);
                                                                           (Transfer.doneBase q54.stage _ q61 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_and _ _ _ _ q44 q53) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                           (@Transfer.tr_std q35 Type ℝ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q66 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q68 :)
                                                                         have q90 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                                           (@Transfer.tr_std q1 ℝ 0) :); have q88 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ x _ q2 q9 q3 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q86 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 y q5) => have q13 := (Transfer.Prog.models_push _
                                                                           (fun ρ => ℝ) q4 _ y _ q5 q12 q6 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x y) _ q13 :);
                                                                           have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x + y) _ (fun i => q2 i + q5 i) (@Transfer.Prog.models_empty q1) q14 :);
                                                                           have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ q5 q9 q6 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :);
                                                                           have q84 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 z q7) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ q7 q15 q8 :);
                                                                           have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (x + y) z) _ q16 :); have q18 := (Transfer.tr_eq _ _ _ _ _ _ q17
                                                                           (@Transfer.tr_std q1 ℝ 1) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ q7 q9 q8 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                           ρ.1.2 ≤ ρ.2) _ _ q19 :); have q23 := (Transfer.tr_and _ _ _ _ q22 (Transfer.tr_and _ _ _ _ q20 q18) :); have q82 := (fun (q24 : Reidx q1)
                                                                           (q25 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q24.run i) ∧ 0 ≤ q5 (q24.run i) ∧ 0 ≤ q7 (q24.run i) ∧ q2 (q24.run i) + q5 (q24.run i) + q7 (q24.run i) = 1) =>
                                                                           have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q2 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q3 q24) :);
                                                                           have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ (fun i => q5 (q24.run i)) q71 (Rep.reidx q6 q24) :); have q73 := (Transfer.Prog.models_push _
                                                                           (fun ρ => ℝ) q4 _ z _ (fun i => q7 (q24.run i)) q72 (Rep.reidx q8 q24) :); have q74 := (@Transfer.Prog.models_assumeProof q24.stage
                                                                           ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ => 0 ≤ ρ.1.1.2 ∧ 0 ≤ ρ.1.2 ∧ 0 ≤ ρ.2 ∧ ρ.1.1.2 + ρ.1.2 + ρ.2 = 1) (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1) q59 h
                                                                           (fun i => ⟨⟨⟨PUnit.unit, q2 (q24.run i)⟩, q5 (q24.run i)⟩, q7 (q24.run i)⟩) q25 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (Transfer.doneClose _ _ q70) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Distribution) (fixed Distribution) _ q29 _ (fun (i : ShelfModel.Sample) =>
                                                                           @Distribution.mk (q2 (q24.run i)) (q5 (q24.run i)) (q7 (q24.run i)) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                           (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun
                                                                           (ρ : PUnit.{1}) => Real) => Real) => Real) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                           Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => Real) => And
                                                                           (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.1.2) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0)
                                                                           (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (@Eq Real
                                                                           (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ρ.1.1.2 ρ.1.2) ρ.2) (@OfNat.ofNat Real (nat_lit 1)
                                                                           (@One.toOfNat1 Real Real.instOne)))))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) =>
                                                                           Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => Real) (@Sigma.mk
                                                                           (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                           Real) PUnit.unit (q2 (@Reidx.run q1 q24 i))) (q5 (@Reidx.run q1 q24 i))) (q7 (@Reidx.run q1 q24 i))) (q25 i)).2)) (@Transfer.Prog.models_empty q24.stage) q75 :);
                                                                           have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q76 :); have q78 := (Transfer.tr_eq _ _ (b q29) _ _ _ q77 (Rep.reidx q6 q24) :);
                                                                           have q80 := (fun (q79 : ShelfModel.Sample) => q0 _ _ _ (q25 q79) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q78 q80) :) :);
                                                                           (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_and _ _ _ _ q11 q23) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q84 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q88 :)
                                                                         exact Transfer.doneClose _ _ q90); clear x y z h; intro x y z h); rfl
@[simp] theorem c_make (x y z : ℝˢ) (h) : (make x y z h).c = z := by (suffices q0 : ∀ (x5 : ℝ), ∀ (x6 : ℝ), ∀ (x7 : ℝ), ∀ (x8 : 0 ≤ x5 ∧ 0 ≤ x6 ∧ 0 ≤ x7 ∧ x5 + x6 + x7 = 1), @Eq ℝ (@Distribution.c
                                                                        ({ a := x5, b := x6, c := x7, spec := make._proof_1 ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩ })) x7 from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         let q4 := fixed ℝ
                                                                         let q29 := make x y z h
                                                                         have q34 := fun (q26 : ShelfModel.Stage) => have q32 := (fun (q27 : ShelfModel.Sample → Distribution) (q28 : Rep q26 q29 q27) =>
                                                                           have q30 := (Transfer.Prog.models_push _ (fun ρ => Distribution) (fixed Distribution) _ q29 _ q27 (@Transfer.Prog.models_empty q26) q28 :);
                                                                           have q31 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.c) _ q4 _ q30 (@Transfer.tr_std q26 Type ℝ) :); (Transfer.doneBase q26 _ q31 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Distribution) q32 :)
                                                                         let q59 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q4
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty x) y) z
                                                                         have q70 := fun (q35 : ShelfModel.Stage) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q35)
                                                                           (@Transfer.tr_std q35 ℝ 0) :); have q68 := (fun (q36 : ShelfModel.Sample → ℝ) (q37 : Rep q35 x q36) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ x _ q36 q42 q37 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q66 := (fun (q38 : ShelfModel.Sample → ℝ)
                                                                           (q39 : Rep q35 y q38) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x + y) _ (fun i => q36 i + q38 i) (@Transfer.Prog.models_empty q35)
                                                                           (@Transfer.Prog.rep_read q35 _ _ _ _ q4 (@instAddHy._proof_1 ℝ Real.instAdd x y) _ (@Transfer.Prog.models_push q35 _ _ q4 _ y _ q38 (@Transfer.Prog.models_push q35
                                                                           (PUnit.{1}) _ q4 _ x _ q36 (@Transfer.Prog.models_empty q35) q37) q39)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ q38 q42 q39 :);
                                                                           have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q64 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q35 z q40) =>
                                                                           have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ q40 q45 q41 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd
                                                                           (x + y) z) _ q46 :); have q48 := (Transfer.tr_eq _ _ _ _ _ _ q47 (@Transfer.tr_std q35 ℝ 1) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ z _ q40 q42 q41 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :); have q53 := (Transfer.tr_and _ _ _ _ q52
                                                                           (Transfer.tr_and _ _ _ _ q50 q48) :); have q62 := (fun (q54 : Reidx q35) (q55 : ∀ (i : ShelfModel.Sample), 0 ≤ q36 (q54.run i) ∧ 0 ≤ q38 (q54.run i) ∧ 0 ≤ q40
                                                                           (q54.run i) ∧ q36 (q54.run i) + q38 (q54.run i) + q40 (q54.run i) = 1) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q36 (q54.run i))
                                                                           (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q37 q54) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ (fun i => q38 (q54.run i)) q56
                                                                           (Rep.reidx q39 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ (fun i => q40 (q54.run i)) q57 (Rep.reidx q41 q54) :);
                                                                           have q60 := (@Transfer.Prog.models_assumeProof q54.stage ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ =>
                                                                           0 ≤ ρ.1.1.2 ∧ 0 ≤ ρ.1.2 ∧ 0 ≤ ρ.2 ∧ ρ.1.1.2 + ρ.1.2 + ρ.2 = 1) (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1) q59 h (fun i => ⟨⟨⟨PUnit.unit, q36 (q54.run i)⟩, q38
                                                                           (q54.run i)⟩, q40 (q54.run i)⟩) q55 q58 :); have q61 := (Transfer.Prog.fits _ (fun ρ => Distribution) (fun ρ =>
                                                                           { a := ρ.1.1.1.2, b := ρ.1.1.2, c := ρ.1.2, spec := ρ.2 }) _ (fixed Distribution) _ q60 (@Transfer.tr_std q54.stage Type Distribution) :);
                                                                           (Transfer.doneBase q54.stage _ q61 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_and _ _ _ _ q44 q53) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                           (@Transfer.tr_std q35 Type ℝ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q66 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q68 :)
                                                                         have q90 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                                           (@Transfer.tr_std q1 ℝ 0) :); have q88 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ x _ q2 q9 q3 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q4 _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q86 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 y q5) => have q13 := (Transfer.Prog.models_push _
                                                                           (fun ρ => ℝ) q4 _ y _ q5 q12 q6 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x y) _ q13 :);
                                                                           have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x + y) _ (fun i => q2 i + q5 i) (@Transfer.Prog.models_empty q1) q14 :);
                                                                           have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ q5 q9 q6 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :);
                                                                           have q84 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 z q7) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ q7 q15 q8 :);
                                                                           have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (x + y) z) _ q16 :); have q18 := (Transfer.tr_eq _ _ _ _ _ _ q17
                                                                           (@Transfer.tr_std q1 ℝ 1) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z _ q7 q9 q8 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                           ρ.1.2 ≤ ρ.2) _ _ q19 :); have q23 := (Transfer.tr_and _ _ _ _ q22 (Transfer.tr_and _ _ _ _ q20 q18) :); have q82 := (fun (q24 : Reidx q1)
                                                                           (q25 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q24.run i) ∧ 0 ≤ q5 (q24.run i) ∧ 0 ≤ q7 (q24.run i) ∧ q2 (q24.run i) + q5 (q24.run i) + q7 (q24.run i) = 1) =>
                                                                           have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q2 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q3 q24) :);
                                                                           have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ (fun i => q5 (q24.run i)) q71 (Rep.reidx q6 q24) :); have q73 := (Transfer.Prog.models_push _
                                                                           (fun ρ => ℝ) q4 _ z _ (fun i => q7 (q24.run i)) q72 (Rep.reidx q8 q24) :); have q74 := (@Transfer.Prog.models_assumeProof q24.stage
                                                                           ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ => 0 ≤ ρ.1.1.2 ∧ 0 ≤ ρ.1.2 ∧ 0 ≤ ρ.2 ∧ ρ.1.1.2 + ρ.1.2 + ρ.2 = 1) (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1) q59 h
                                                                           (fun i => ⟨⟨⟨PUnit.unit, q2 (q24.run i)⟩, q5 (q24.run i)⟩, q7 (q24.run i)⟩) q25 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (Transfer.doneClose _ _ q70) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Distribution) (fixed Distribution) _ q29 _ (fun (i : ShelfModel.Sample) =>
                                                                           @Distribution.mk (q2 (q24.run i)) (q5 (q24.run i)) (q7 (q24.run i)) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                           (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun
                                                                           (ρ : PUnit.{1}) => Real) => Real) => Real) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                           Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => Real) => And
                                                                           (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.1.2) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0)
                                                                           (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (@Eq Real
                                                                           (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ρ.1.1.2 ρ.1.2) ρ.2) (@OfNat.ofNat Real (nat_lit 1)
                                                                           (@One.toOfNat1 Real Real.instOne)))))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) =>
                                                                           Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => Real) (@Sigma.mk
                                                                           (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                           Real) PUnit.unit (q2 (@Reidx.run q1 q24 i))) (q5 (@Reidx.run q1 q24 i))) (q7 (@Reidx.run q1 q24 i))) (q25 i)).2)) (@Transfer.Prog.models_empty q24.stage) q75 :);
                                                                           have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q76 :); have q78 := (Transfer.tr_eq _ _ (c q29) _ _ _ q77 (Rep.reidx q8 q24) :);
                                                                           have q80 := (fun (q79 : ShelfModel.Sample) => q0 _ _ _ (q25 q79) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q78 q80) :) :);
                                                                           (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_and _ _ _ _ q11 q23) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q84 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q88 :)
                                                                         exact Transfer.doneClose _ _ q90); clear x y z h; intro x y z h); rfl

variable (w : Weights) {g : Scale}

theorem spec :
    0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c ∧ w.a + w.b + w.c = 1 := by
  (suffices q0 : ∀ (w : Distribution), 0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c ∧ w.a + w.b + w.c = 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Distribution) (q7 : Rep q5 w q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Distribution) (fixed Distribution) _ w _ q6
        (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q9 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Distribution) q10 :)
      have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Distribution) (q19 : Rep q17 w q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Distribution) (fixed Distribution) _ w _ q18
        (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ (fixed ℝ) _ q20 (@Transfer.tr_std q17 Type ℝ) :); (Transfer.doneBase q17 _ q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Distribution) q22 :)
      have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → Distribution) (q30 : Rep q28 w q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Distribution) (fixed Distribution) _ w _ q29
        (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.c) _ (fixed ℝ) _ q31 (@Transfer.tr_std q28 Type ℝ) :); (Transfer.doneBase q28 _ q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Distribution) q33 :)
      have q39 := @instAddHy._proof_1 ℝ Real.instAdd (a w + b w) (c w)
      have q49 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q47 := (fun
        (q2 : ShelfModel.Sample → Distribution) (q3 : Rep q1 w q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Distribution) (fixed Distribution) _ w _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a w) _ (fun i => (q2 i).a) q4 q14 :); have q16 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q13 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (b w) _ (fun i => (q2 i).b) q4 q25 :);
        have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q13 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (c w) _ (fun i => (q2 i).c) q4 q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (a w) (b w)) _
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) q14) q25) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a w + b w) _
        (fun i => (q2 i).a + (q2 i).b) (@Transfer.Prog.models_empty q1) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (c w) _ (fun i => (q2 i).c) q41 q36 :); have q43 := (Transfer.tr_eq _ _ _ _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q42) (@Transfer.tr_std q1 ℝ 1) :); have q44 := (Transfer.tr_and _ _ _ _ q27 (Transfer.tr_and _ _ _ _ q38 q43) :); have q46 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q16 q44) (fun
        (q45 : ShelfModel.Sample) => q0 (q2 q45)) :); (Transfer.doneBase q1 _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Distribution) q47 :)
      exact Transfer.doneClose _ _ q49); clear w spec; intro w); exact w.spec

def avg3 (x y z : ℝˢ) := w.a*x + w.b*y + w.c*z

/-- Mean in the internal reals. -/
def avg (f : Pin → ℝˢ) := w.avg3 (f .a) (f .b) (f .c)

theorem legal_avg : Legal avg := by unfold avg; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Distribution) (fun ρ => ℝ) (fun ρ => ρ.2.a)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Distribution) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Plot.app a_1 (legal_auto Pin.a J_1)))))
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Distribution) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Distribution) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1)))))) (Plot.app a_1 (legal_auto Pin.b J_1))))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
  ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Distribution) (fun ρ => ℝ) (fun ρ => ρ.2.c) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Distribution)
  (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Plot.app a_1 (legal_auto Pin.c J_1)))))

/-- Mean in the residue. -/
def E (f : Pin → g.R) :=
  (g.res w.a)*f .a + (g.res w.b)*f .b + (g.res w.c)*f .c

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem legal_E : Legal (E (g:=g)) := by
  change Legal (fun (w : Weights) (f : Pin → g.R) =>
    g.res' w.a (by (set_option backward.isDefEq.respectTransparency false in
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    let q5 := Tropic.Step.one q4
                    have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                    let q9 := a w + b w + c w
                    let q10 := Tropic.Op.sub q4 q9 q5
                    let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => a w) fun h => b w)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => a w + b w) fun h => c w)
                      (Tropic.fork q4 5 (fun h => q9) fun h => q10)) }
                    have q12 := Tropic.spot_intro q4 q11 3 (a w + b w) 15 rfl rfl
                    have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q9)
                    have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q5)
                    have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                    have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _
                      (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) rfl)) _ q15
                    have q19 := Tropic.Lin.ofGood _ _ true (a w) false _ _ (Tropic.spot_intro q4 q11 2 (b w) 15 rfl rfl) (And.left (@And.right _ _ (@spec w)))
                    have q20 := And.left (@And.right _ _ (@And.right _ _ (@spec w)))
                    have q21 := Tropic.Lin.ofGood _ _ true (a w) false _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) q20
                    have q22 := And.right (@And.right _ _ (@And.right _ _ (@spec w)))
                    have q23 := @Iff.mp (q9 = 1) (Tropic.Good q4 false false q10) (Tropic.Op.eqSub q4 q9 q5) q22
                    have q24 := Tropic.Lin.ofGood q4 q11 true (a w) true q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) (Tropic.Step.of_zero _ _ true q23)
                    have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q24
                    have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q19 _ q25
                    have q33 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                    have q35 := fun (q1 : ¬Scale.Mod g (a w)) => have q29 := (fun (q27 : Tropic.Good q4 true true (a w)) => have q28 := (Tropic.Step.sign_zero q4 (a w) (@And.left _ _ (@spec w)) q27 :); (Tropic.Step.cmp_z q4 (Scale.v g)
                      (a w) q5 q1 q28 :) :); have q31 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (a w) q5) => have q17 := (Tropic.Lin.ofSmall q4 q11 true (a w) true q5 (Tropic.Pack.spot (Nat.pow 15 0))
                      (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) q8 :); have q18 := (@Tropic.Lin.plus.{0} q4 q11 true (a w) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                      (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                      (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (a w) _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q17 :); (Tropic.Lin.finish q4 q11 true (a w) true (Tropic.Pack.spot (Nat.pow 15 1))
                      (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))
                      (Tropic.Lin.plus _ _ _ _ _ q18 _ q26) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 (a w) 15 rfl rfl) _ _
                      (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q4 (Scale.v g) (a w) q5 q1) (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (a w) 15 rfl rfl) q1 q7 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                    exact Classical.byContradiction q35)) * f .a + g.res' w.b (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                   let q5 := Tropic.Step.one q4
                                                                                   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                   let q9 := a w + b w + c w
                                                                                   let q10 := Tropic.Op.sub q4 q9 q5
                                                                                   let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => b w) fun h => a w))
                                                                                                                      (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => a w + b w) fun h => c w) (Tropic.fork q4 5 (fun h => q9) fun h => q10)) }
                                                                                   have q12 := Tropic.spot_intro q4 q11 3 (a w + b w) 15 rfl rfl
                                                                                   have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (@Eq.refl (Obj.El
                                                                                     (fixed ℝ)) q9)
                                                                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q5)
                                                                                   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                                   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _
                                                                                     (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) rfl)) _ q15
                                                                                   have q19 := Tropic.Lin.ofGood _ _ true (b w) false _ _ (Tropic.spot_intro q4 q11 2 (a w) 15 rfl rfl) (And.left (spec w))
                                                                                   have q20 := Tropic.Lin.ofGood _ _ true (b w) false _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) (@And.left _ _ (@And.right _ _ (@And.right _ _
                                                                                     (spec w))))
                                                                                   have q21 := @Iff.mp (q9 = 1) (Tropic.Good q4 false false q10) (Tropic.Op.eqSub q4 q9 q5) (@And.right _ _ (@And.right _ _ (@And.right _ _ (spec w))))
                                                                                   have q22 := Tropic.Lin.ofGood q4 q11 true (b w) true q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl)
                                                                                     (Tropic.Step.of_zero _ _ true q21)
                                                                                   have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q22
                                                                                   have q24 := Tropic.Lin.plus q4 q11 true (b w) (Tropic.Pack.spot (Nat.pow 15 2)) q19 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 15 6)))) q23
                                                                                   have q31 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                                                                   have q33 := fun (q1 : ¬Scale.Mod g (b w)) => have q27 := (fun (q25 : Tropic.Good q4 true true (b w)) => have q26 := (Tropic.Step.sign_zero q4 (b w)
                                                                                     (@And.left _ _ (@And.right _ _ (spec w))) q25 :); (Tropic.Step.cmp_z q4 (Scale.v g) (b w) q5 q1 q26 :) :); have q29 := (fun (q8 : ¬Tropic.Cmp q4
                                                                                     (Tropic.Step.two q4) (b w) q5) => have q17 := (Tropic.Lin.ofSmall q4 q11 true (b w) true q5 (Tropic.Pack.spot (Nat.pow 15 0))
                                                                                     (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) q8 :); have q18 := (@Tropic.Lin.plus.{0} q4 q11 true (b w) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4)))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                                                                     (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (b w) _ q16) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 15 0))) q17 :); (Tropic.Lin.finish q4 q11 true (b w) true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl)
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                                     (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q24) 0
                                                                                     (@Tropic.checked q4 q11 _ 15 rfl rfl) q27 :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 (b w) 15 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z q4 (Scale.v g) (b w) q5 q1) (Tropic.Mag.twoMark q4
                                                                                     (Scale.v g)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1
                                                                                     (b w) 15 rfl rfl) q1 q7 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                                   exact Classical.byContradiction q33)) * f .b + g.res' w.c (by 
                                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                let q5 := Tropic.Step.one q4
                                                                                have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                let q9 := a w + b w + c w
                                                                                let q10 := Tropic.Op.sub q4 q9 q5
                                                                                let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => c w) fun h => a w))
                                                                                                                   (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => b w) fun h => a w + b w) (Tropic.fork q4 5 (fun h => q9) fun h => q10)) }
                                                                                have q12 := Tropic.spot_intro q4 q11 4 (a w + b w) 15 rfl rfl
                                                                                have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (@Eq.refl (Obj.El
                                                                                  (fixed ℝ)) q9)
                                                                                have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q5)
                                                                                have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                                have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _
                                                                                  (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) rfl)) _ q15
                                                                                have q19 := Tropic.Lin.ofGood _ _ true (c w) false _ _ (Tropic.spot_intro q4 q11 2 (a w) 15 rfl rfl) (And.left (spec w))
                                                                                have q20 := Tropic.Lin.ofGood _ _ true (c w) false _ _ (Tropic.spot_intro q4 q11 3 (b w) 15 rfl rfl) (And.left (@And.right _ _ (spec w)))
                                                                                have q21 := @Iff.mp (q9 = 1) (Tropic.Good q4 false false q10) (Tropic.Op.eqSub q4 q9 q5) (@And.right _ _ (@And.right _ _ (@And.right _ _ (spec w))))
                                                                                have q22 := Tropic.Lin.ofGood q4 q11 true (c w) true q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl)
                                                                                  (Tropic.Step.of_zero _ _ true q21)
                                                                                have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q22
                                                                                have q24 := Tropic.Lin.plus q4 q11 true (c w) (Tropic.Pack.spot (Nat.pow 15 2)) q19 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 15 6)))) q23
                                                                                have q31 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                                                                have q33 := fun (q1 : ¬Scale.Mod g (c w)) => have q27 := (fun (q25 : Tropic.Good q4 true true (c w)) => have q26 := (Tropic.Step.sign_zero q4 (c w)
                                                                                  (@And.left _ _ (@And.right _ _ (@And.right _ _ (spec w)))) q25 :); (Tropic.Step.cmp_z q4 (Scale.v g) (c w) q5 q1 q26 :) :); have q29 := (fun
                                                                                  (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (c w) q5) => have q17 := (Tropic.Lin.ofSmall q4 q11 true (c w) true q5 (Tropic.Pack.spot (Nat.pow 15 0))
                                                                                  (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) q8 :); have q18 := (@Tropic.Lin.plus.{0} q4 q11 true (c w) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (c w) _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q17 :);
                                                                                  (Tropic.Lin.finish q4 q11 true (c w) true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                                                  (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q24) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q27 :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                  (Tropic.spot_intro q4 q11 1 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z q4 (Scale.v g)
                                                                                  (c w) q5 q1) (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q4 q11 1 (c w) 15 rfl rfl) q1 q7 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                                exact Classical.byContradiction q33)) * f .c)
  (set_option backward.isDefEq.respectTransparency false in
   let q6 := fixed Distribution
   let q11 := Space.witness (internalSpace Dyn)
   let q12 := Space.hom (internalSpace Dyn) q11
   let q17 := fun (ρ : PUnit.{1}) => Distribution
   let q19 := fixed ℝ
   have q34 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q35 : Tropic.Kit := { K := Obj.El q19, field := instFieldHy, order := instLinearOrderHy, strict := q34 }
   let q36 := Tropic.Step.one q35
   have q38 := fun (q33 : Tropic.Good q35 false false q36) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q33)
   let q40 := Tropic.Step.two q35
   let q41 := fun (h : ℕ) => q36
   have q306 := fun (q272 : Weights) => have q275 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a q272) fun h => b q272)) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => a q272 + b q272) fun h => c q272) (Tropic.fork q35 5 (fun h => a q272 + b q272 + c q272) fun h => Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) }) 3 (a q272 + b q272) 15 rfl rfl :); have q276 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a q272) fun h => b q272)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q272 + b q272) fun h => c q272) (Tropic.fork q35 5 (fun h =>
     a q272 + b q272 + c q272) fun h => Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) }) 4 (c q272) 15 rfl rfl :); have q277 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a q272) fun h => b q272)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q272 + b q272) fun h => c q272) (Tropic.fork q35 5 (fun h =>
     a q272 + b q272 + c q272) fun h => Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) }) 5 (a q272 + b q272 + c q272) 15 rfl rfl :); have q278 := (Tropic.Lin.radd _ _ _ _ q275 _ _ q276 _ _ q277 (@Eq.refl (Obj.El q19)
     (a q272 + b q272 + c q272)) :); have q279 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q35 _ 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 0 q36 15 rfl rfl) _ _ q277 (@Tropic.Op.subRow q35 _ q36) :);
     have q280 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q278) _ q279 :); have q281 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _ (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 1 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro q35 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 3 _ 15 rfl rfl) rfl)) _ q280 :); have q282 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a q272) fun h => b q272)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q272 + b q272) fun h => c q272) (Tropic.fork q35 5 (fun h =>
     a q272 + b q272 + c q272) fun h => Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) }) 0 q36 15 rfl rfl :); have q284 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a q272) fun h => b q272)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q272 + b q272) fun h => c q272) (Tropic.fork q35 5 (fun h =>
     a q272 + b q272 + c q272) fun h => Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) }) 2 (b q272) 15 rfl rfl :); have q285 := (Tropic.Lin.ofGood _ _ true (a q272) false _ _ q284 (And.left (@And.right _ _ (@spec q272))) :);
     have q286 := (And.left (@And.right _ _ (@And.right _ _ (@spec q272))) :); have q287 := (Tropic.Lin.ofGood _ _ true (a q272) false _ _ q276 q286 :); have q288 := (And.right (@And.right _ _ (@And.right _ _ (@spec q272))) :);
     have q289 := (@Iff.mp (a q272 + b q272 + c q272 = 1) (Tropic.Good q35 false false (Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) (@Tropic.Op.eqSub q35 _ q36) q288 :); have q290 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a q272) fun h => b q272)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q272 + b q272) fun h => c q272) (Tropic.fork q35 5 (fun h =>
     a q272 + b q272 + c q272) fun h => Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) }) 6 (Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36) 15 rfl rfl :); have q291 := (Tropic.Lin.ofGood _ _ _ (a q272) _ _ _ q290
     (Tropic.Step.of_zero _ _ true q289) :); have q292 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q287 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q291 :); have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 15 2)) q285 _ q292 :); have q301 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a q272) fun h => b q272)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h =>
     a q272 + b q272) fun h => c q272) (Tropic.fork q35 5 (fun h => a q272 + b q272 + c q272) fun h => Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) }) 1 (a q272) 15 rfl rfl :); have q303 := (Tropic.checked q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a q272) fun h => b q272)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q272 + b q272) fun h => c q272) (Tropic.fork q35 5 (fun h =>
     a q272 + b q272 + c q272) fun h => Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl :); have q305 := (fun (q273 : ¬Scale.Mod g (a q272)) => have q297 := (fun (q294 : Tropic.Good q35 true true (a q272)) =>
     have q295 := (Tropic.Step.sign_zero q35 (a q272) (@And.left _ _ (@spec q272)) q294 :); (Tropic.Step.cmp_z q35 (Scale.v g) (a q272) q36 q273 q295 :) :); have q299 := (fun (q274 : ¬Tropic.Cmp q35 q40 (a q272) q36) =>
     have q283 := (Tropic.Lin.plus q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a q272) fun h => b q272)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q272 + b q272) fun h => c q272)
     (Tropic.fork q35 5 (fun h => a q272 + b q272 + c q272) fun h => Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) }) true (a q272) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
     (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))
     (Tropic.Lin.ofZero _ _ true (a q272) _ q281) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q282 q274) :); (Tropic.Lin.finish q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a q272) fun h => b q272)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q272 + b q272) fun h => c q272) (Tropic.fork q35 5 (fun h =>
     a q272 + b q272 + c q272) fun h => Tropic.Op.sub q35 (a q272 + b q272 + c q272) q36)) }) true (a q272) true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q35 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
     (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q283 _ q293) 0 (@Tropic.checked q35 _ _ 15 rfl rfl) q297 :) :); have q300 := (Tropic.Step.cmp_z q35 (Scale.v g) (a q272) q36 q273 :);
     have q302 := (Tropic.Mag.weak _ _ _ _ _ _ q301 _ _ q282 (Classical.byContradiction q299) q300 (Tropic.Mag.twoMark q35 (Scale.v g)) :); have q304 := (Tropic.Mag.forceOut _ _ _ _ _ _ q282 _ _ q301 q273 q38 _ q302 q303 :);
     (Tropic.Mag.finish _ _ q304 :) :); (Classical.byContradiction q305 :)
   have q341 := fun (q307 : Weights) => have q310 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b q307) fun h => a q307)) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => a q307 + b q307) fun h => c q307) (Tropic.fork q35 5 (fun h => a q307 + b q307 + c q307) fun h => Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36)) }) 3 (a q307 + b q307) 15 rfl rfl :); have q311 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b q307) fun h => a q307)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q307 + b q307) fun h => c q307) (Tropic.fork q35 5 (fun h =>
     a q307 + b q307 + c q307) fun h => Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36)) }) 4 (c q307) 15 rfl rfl :); have q312 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b q307) fun h => a q307)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q307 + b q307) fun h => c q307) (Tropic.fork q35 5 (fun h =>
     a q307 + b q307 + c q307) fun h => Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36)) }) 5 (a q307 + b q307 + c q307) 15 rfl rfl :); have q313 := (Tropic.Lin.radd _ _ _ _ q310 _ _ q311 _ _ q312 (@Eq.refl (Obj.El q19)
     (a q307 + b q307 + c q307)) :); have q314 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q35 _ 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 0 q36 15 rfl rfl) _ _ q312 (@Tropic.Op.subRow q35 _ q36) :);
     have q315 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q313) _ q314 :); have q316 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _ (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 2 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro q35 _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 3 _ 15 rfl rfl) rfl)) _ q315 :); have q317 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b q307) fun h => a q307)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q307 + b q307) fun h => c q307) (Tropic.fork q35 5 (fun h =>
     a q307 + b q307 + c q307) fun h => Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36)) }) 0 q36 15 rfl rfl :); have q319 := (And.left (@And.right _ _ (@And.right _ _ (@spec q307))) :); have q320 := (Tropic.Lin.ofGood _ _ true
     (b q307) false _ _ q311 q319 :); have q321 := (And.right (@And.right _ _ (@And.right _ _ (@spec q307))) :); have q322 := (@Iff.mp (a q307 + b q307 + c q307 = 1) (Tropic.Good q35 false false (Tropic.Op.sub q35
     (a q307 + b q307 + c q307) q36)) (@Tropic.Op.eqSub q35 _ q36) q321 :); have q323 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b q307) fun h => a q307)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q307 + b q307) fun h => c q307) (Tropic.fork q35 5 (fun h =>
     a q307 + b q307 + c q307) fun h => Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36)) }) 6 (Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36) 15 rfl rfl :); have q324 := (Tropic.Lin.ofGood _ _ _ (b q307) _ _ _ q323
     (Tropic.Step.of_zero _ _ true q322) :); have q325 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q320 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q324 :); have q326 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b q307) fun h => a q307)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q307 + b q307) fun h => c q307) (Tropic.fork q35 5 (fun h =>
     a q307 + b q307 + c q307) fun h => Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36)) }) 2 (a q307) 15 rfl rfl :); have q327 := (Tropic.Lin.ofGood _ _ true (b q307) false _ _ q326 (And.left (spec q307)) :);
     have q328 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q327 _ q325 :); have q336 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b q307) fun h => a q307)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q307 + b q307) fun h => c q307) (Tropic.fork q35 5 (fun h =>
     a q307 + b q307 + c q307) fun h => Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36)) }) 1 (b q307) 15 rfl rfl :); have q338 := (Tropic.checked q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b q307) fun h => a q307)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q307 + b q307) fun h => c q307) (Tropic.fork q35 5 (fun h =>
     a q307 + b q307 + c q307) fun h => Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl :); have q340 := (fun (q308 : ¬Scale.Mod g (b q307)) => have q332 := (fun (q329 : Tropic.Good q35 true true (b q307)) =>
     have q330 := (Tropic.Step.sign_zero q35 (b q307) (@And.left _ _ (@And.right _ _ (spec q307))) q329 :); (Tropic.Step.cmp_z q35 (Scale.v g) (b q307) q36 q308 q330 :) :); have q334 := (fun (q309 : ¬Tropic.Cmp q35 q40 (b q307) q36) =>
     have q318 := (Tropic.Lin.plus q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b q307) fun h => a q307)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q307 + b q307) fun h => c q307)
     (Tropic.fork q35 5 (fun h => a q307 + b q307 + c q307) fun h => Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36)) }) true (b q307) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
     (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))
     (Tropic.Lin.ofZero _ _ true (b q307) _ q316) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q317 q309) :); (Tropic.Lin.finish q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b q307) fun h => a q307)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a q307 + b q307) fun h => c q307) (Tropic.fork q35 5 (fun h =>
     a q307 + b q307 + c q307) fun h => Tropic.Op.sub q35 (a q307 + b q307 + c q307) q36)) }) true (b q307) true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q35 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
     (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q318 _ q328) 0 (@Tropic.checked q35 _ _ 15 rfl rfl) q332 :) :); have q335 := (Tropic.Step.cmp_z q35 (Scale.v g) (b q307) q36 q308 :);
     have q337 := (Tropic.Mag.weak _ _ _ _ _ _ q336 _ _ q317 (Classical.byContradiction q334) q335 (Tropic.Mag.twoMark q35 (Scale.v g)) :); have q339 := (Tropic.Mag.forceOut _ _ _ _ _ _ q317 _ _ q336 q308 q38 _ q337 q338 :);
     (Tropic.Mag.finish _ _ q339 :) :); (Classical.byContradiction q340 :)
   have q375 := fun (q342 : Weights) => have q345 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c q342) fun h => a q342)) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => b q342) fun h => a q342 + b q342) (Tropic.fork q35 5 (fun h => a q342 + b q342 + c q342) fun h => Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36)) }) 4 (a q342 + b q342) 15 rfl rfl :); have q346 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c q342) fun h => a q342)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b q342) fun h => a q342 + b q342) (Tropic.fork q35 5 (fun h =>
     a q342 + b q342 + c q342) fun h => Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36)) }) 1 (c q342) 15 rfl rfl :); have q347 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c q342) fun h => a q342)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b q342) fun h => a q342 + b q342) (Tropic.fork q35 5 (fun h =>
     a q342 + b q342 + c q342) fun h => Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36)) }) 5 (a q342 + b q342 + c q342) 15 rfl rfl :); have q348 := (Tropic.Lin.radd _ _ _ _ q345 _ _ q346 _ _ q347 (@Eq.refl (Obj.El q19)
     (a q342 + b q342 + c q342)) :); have q349 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q35 _ 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 0 q36 15 rfl rfl) _ _ q347 (@Tropic.Op.subRow q35 _ q36) :);
     have q350 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q348) _ q349 :); have q351 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _ (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 2 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro q35 _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 4 _ 15 rfl rfl) rfl)) _ q350 :); have q352 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c q342) fun h => a q342)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b q342) fun h => a q342 + b q342) (Tropic.fork q35 5 (fun h =>
     a q342 + b q342 + c q342) fun h => Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36)) }) 0 q36 15 rfl rfl :); have q354 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c q342) fun h => a q342)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b q342) fun h => a q342 + b q342) (Tropic.fork q35 5 (fun h =>
     a q342 + b q342 + c q342) fun h => Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36)) }) 3 (b q342) 15 rfl rfl :); have q355 := (Tropic.Lin.ofGood _ _ true (c q342) false _ _ q354 (And.left (@And.right _ _ (@spec q342))) :);
     have q356 := (And.right (@And.right _ _ (@And.right _ _ (@spec q342))) :); have q357 := (@Iff.mp (a q342 + b q342 + c q342 = 1) (Tropic.Good q35 false false (Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36))
     (@Tropic.Op.eqSub q35 _ q36) q356 :); have q358 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c q342) fun h => a q342)) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => b q342) fun h => a q342 + b q342) (Tropic.fork q35 5 (fun h => a q342 + b q342 + c q342) fun h => Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36)) }) 6 (Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36) 15 rfl rfl :);
     have q359 := (Tropic.Lin.ofGood _ _ _ (c q342) _ _ _ q358 (Tropic.Step.of_zero _ _ true q357) :); have q360 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q355 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 6))) q359 :); have q361 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c q342) fun h => a q342)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b q342)
     fun h => a q342 + b q342) (Tropic.fork q35 5 (fun h => a q342 + b q342 + c q342) fun h => Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36)) }) 2 (a q342) 15 rfl rfl :); have q362 := (Tropic.Lin.ofGood _ _ true (c q342) false _ _ q361
     (And.left (spec q342)) :); have q363 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q362 _ q360 :); have q372 := (Tropic.checked q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c q342) fun h => a q342)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b q342) fun h => a q342 + b q342) (Tropic.fork q35 5 (fun h =>
     a q342 + b q342 + c q342) fun h => Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl :); have q374 := (fun (q343 : ¬Scale.Mod g (c q342)) => have q367 := (fun (q364 : Tropic.Good q35 true true (c q342)) =>
     have q365 := (Tropic.Step.sign_zero q35 (c q342) (@And.left _ _ (@And.right _ _ (@And.right _ _ (spec q342)))) q364 :); (Tropic.Step.cmp_z q35 (Scale.v g) (c q342) q36 q343 q365 :) :); have q369 := (fun (q344 : ¬Tropic.Cmp q35 q40
     (c q342) q36) => have q353 := (Tropic.Lin.plus q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c q342) fun h => a q342)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b q342) fun h =>
     a q342 + b q342) (Tropic.fork q35 5 (fun h => a q342 + b q342 + c q342) fun h => Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36)) }) true (c q342) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
     (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (c q342) _ q351) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q352 q344) :); (Tropic.Lin.finish q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c q342) fun h => a q342)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b q342) fun h => a q342 + b q342) (Tropic.fork q35 5 (fun h =>
     a q342 + b q342 + c q342) fun h => Tropic.Op.sub q35 (a q342 + b q342 + c q342) q36)) }) true (c q342) true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q35 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
     (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q353 _ q363) 0 (@Tropic.checked q35 _ _ 15 rfl rfl) q367 :) :); have q370 := (Tropic.Step.cmp_z q35 (Scale.v g) (c q342) q36 q343 :);
     have q371 := (Tropic.Mag.weak _ _ _ _ _ _ q346 _ _ q352 (Classical.byContradiction q369) q370 (Tropic.Mag.twoMark q35 (Scale.v g)) :); have q373 := (Tropic.Mag.forceOut _ _ _ _ _ _ q352 _ _ q346 q343 q38 _ q371 q372 :);
     (Tropic.Mag.finish _ _ q373 :) :); (Classical.byContradiction q374 :)
   exact fun (q1 : Probe) => have q271 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Weights) (q5 : Plot q4) => have q166 := (fun (q7 : Probe) (q8 : Obj.El (Arr q7.obj q2.obj))
     (q9 : Obj.El q7.obj → Pin → Scale.R g) (q10 : Plot q9) => have q24 := (fun (q13 : Obj.El q7.obj) => have q23 := (fun (q14 : ShelfModel.Stage) => have q21 := (fun (q15 : ShelfModel.Sample → Distribution) (q16 : Rep q14 (q4
     (ieval q8 q13)) q15) => have q18 := (Transfer.Prog.models_push _ q17 q6 _ (q4 (ieval q8 q13)) _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ q19 _ q18
     (@Transfer.tr_std q14 Type ℝ) :); (Transfer.doneBase q14 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Distribution) q21 :) :); (Transfer.doneClose _ _ q23 :) :); have q25 := (@legal_auto _ _ _
     (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q7 :); have q26 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q27 := (Transfer.Prog.plot_push _ q17 q25 (Plot.app (Plot.asLegal q5 q7) q26) :);
     have q28 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' g q7) (fun i => a (q4 (ieval q8 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q27) :); have q70 : (∀ (q29 : Obj.El q7.obj), Scale.Mod g (a (q4 (ieval q8 q29)))) := (fun
     (q29 : Obj.El q7.obj) => let q31 := (q4 (ieval q8 q29) :); let q32 := (a q31 :); let q42 := (q32 + b q31 :); let q43 := (q42 + c q31 :); let q44 := (Tropic.Op.sub q35 q43 q36 :);
     let q45 : (Tropic.Basis q35) := { base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => q32) fun h => b q31)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => q42) fun h => c q31) (Tropic.fork q35 5
     (fun h => q43) fun h => q44)) }; have q46 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q35 q45 3 q42 15 rfl rfl) _ _ (Tropic.spot_intro q35 q45 4 (c q31) 15 rfl rfl) _ _ (Tropic.spot_intro q35 q45 5 q43 15 rfl rfl) (@Eq.refl
     (Obj.El q19) q43) :); have q47 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q35 q45 6 q44 15 rfl rfl) _ _ (Tropic.spot_intro q35 q45 0 q36 15 rfl rfl) _ _ (Tropic.spot_intro q35 q45 5 q43 15 rfl rfl)
     (Tropic.Op.subRow q35 q43 q36) :); have q48 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q46) _ q47 :); have q49 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _ (@Tropic.Lin.radd q35 _ q32 _
     (@Tropic.spot_intro q35 _ 1 q32 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 3 _ 15 rfl rfl) rfl)) _ q48 :); have q52 := (Tropic.Lin.ofGood _ _ true q32 false _ _ (Tropic.spot_intro q35 q45 2
     (b q31) 15 rfl rfl) (And.left (@And.right _ _ (@spec q31))) :); have q53 := (And.left (@And.right _ _ (@And.right _ _ (@spec q31))) :); have q54 := (Tropic.Lin.ofGood _ _ true q32 false _ _ (Tropic.spot_intro q35 q45 4
     (c q31) 15 rfl rfl) q53 :); have q55 := (And.right (@And.right _ _ (@And.right _ _ (@spec q31))) :); have q56 := (@Iff.mp (q43 = 1) (Tropic.Good q35 false false q44) (Tropic.Op.eqSub q35 q43 q36) q55 :);
     have q57 := (Tropic.Lin.ofGood q35 q45 true q32 true q44 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q35 q45 6 q44 15 rfl rfl) (Tropic.Step.of_zero _ _ true q56) :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 15 4)) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q52 _ q58 :); have q67 := (Tropic.checked q35 q45 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl :);
     have q69 := (fun (q30 : ¬Scale.Mod g q32) => have q63 := (fun (q60 : Tropic.Good q35 true true q32) => have q61 := (Tropic.Step.sign_zero q35 q32 (@And.left _ _ (@spec q31)) q60 :); (Tropic.Step.cmp_z q35
     (Scale.v g) q32 q36 q30 q61 :) :); have q65 := (fun (q39 : ¬Tropic.Cmp q35 q40 q32 q36) => have q50 := (Tropic.Lin.ofSmall q35 q45 true q32 true q36 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q35 q45 0 q36 15 rfl rfl) q39 :);
     have q51 := (@Tropic.Lin.plus.{0} q35 q45 true q32 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true q32 _ q49) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0))) q50 :); (Tropic.Lin.finish q35 q45 true q32 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q35 _ 1 q32 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q59) 0 (@Tropic.checked q35 q45 _ 15 rfl rfl) q63 :) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q35 q45 1 q32 15 rfl rfl) _ _
     (Tropic.spot_intro q35 q45 0 q36 15 rfl rfl) (Classical.byContradiction q65) (Tropic.Step.cmp_z q35 (Scale.v g) q32 q36 q30) (Tropic.Mag.twoMark q35 (Scale.v g)) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q35 q45 0 q36 15 rfl rfl) _ _ (Tropic.spot_intro q35 q45 1 q32 15 rfl rfl) q30 q38 _ q66 q67 :); (Tropic.Mag.finish _ _ q68 :) :); (Classical.byContradiction q69 :) :); have q71 := (@Plot.app _ _ _ _ _ _ _ _ q28 q70
     (plot_proof q70) :); have q72 := (Plot.app q10 (@legal_auto _ _ _ instAllLegalPin Pin.a q7) :); have q73 := (Plot.app (Plot.app (@Scale.legal_mul g q7) q71) q72 :); have q83 := (fun (q74 : Obj.El q7.obj) => have q82 := (fun
     (q75 : ShelfModel.Stage) => have q80 := (fun (q76 : ShelfModel.Sample → Distribution) (q77 : Rep q75 (q4 (ieval q8 q74)) q76) => have q78 := (Transfer.Prog.models_push _ q17 q6 _ (q4 (ieval q8 q74)) _ q76
     (@Transfer.Prog.models_empty q75) q77 :); have q79 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ q19 _ q78 (@Transfer.tr_std q75 Type ℝ) :); (Transfer.doneBase q75 _ q79 :) :); (Transfer.dischargeFixed _ _ _ _ _
     (@Transfer.tr_std q75 Type Distribution) q80 :) :); (Transfer.doneClose _ _ q82 :) :); have q84 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' g q7) (fun i => b (q4 (ieval q8 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q27) :);
     have q115 : (∀ (q85 : Obj.El q7.obj), Scale.Mod g (b (q4 (ieval q8 q85)))) := (fun (q85 : Obj.El q7.obj) => let q87 := (q4 (ieval q8 q85) :); let q88 := (b q87 :); let q90 := (a q87 + q88 :); let q91 := (q90 + c q87 :);
     let q92 := (Tropic.Op.sub q35 q91 q36 :); let q93 : (Tropic.Basis q35) := { base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => q88) fun h => a q87)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h =>
     q90) fun h => c q87) (Tropic.fork q35 5 (fun h => q91) fun h => q92)) }; have q94 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q35 q93 3 q90 15 rfl rfl) _ _ (Tropic.spot_intro q35 q93 4 (c q87) 15 rfl rfl) _ _
     (Tropic.spot_intro q35 q93 5 q91 15 rfl rfl) (@Eq.refl (Obj.El q19) q91) :); have q95 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q35 q93 6 q92 15 rfl rfl) _ _ (Tropic.spot_intro q35 q93 0 q36 15 rfl rfl) _ _
     (Tropic.spot_intro q35 q93 5 q91 15 rfl rfl) (Tropic.Op.subRow q35 q91 q36) :); have q96 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q94) _ q95 :); have q97 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _
     (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 2 _ 15 rfl rfl) q88 _ (@Tropic.spot_intro q35 _ 1 q88 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 3 _ 15 rfl rfl) rfl)) _ q96 :);
     have q100 := (Tropic.Lin.ofGood _ _ true q88 false _ _ (Tropic.spot_intro q35 q93 2 (a q87) 15 rfl rfl) (And.left (spec q87)) :); have q101 := (Tropic.Lin.ofGood _ _ true q88 false _ _ (Tropic.spot_intro q35 q93 4 (c q87) 15 rfl rfl)
     (@And.left _ _ (@And.right _ _ (@And.right _ _ (spec q87)))) :); have q102 := (@Iff.mp (q91 = 1) (Tropic.Good q35 false false q92) (Tropic.Op.eqSub q35 q91 q36) (@And.right _ _ (@And.right _ _ (@And.right _ _ (spec q87)))) :);
     have q103 := (Tropic.Lin.ofGood q35 q93 true q88 true q92 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q35 q93 6 q92 15 rfl rfl) (Tropic.Step.of_zero _ _ true q102) :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 15 4)) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q103 :); have q105 := (Tropic.Lin.plus q35 q93 true q88 (Tropic.Pack.spot (Nat.pow 15 2)) q100 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q104 :); have q114 := (fun (q86 : ¬Scale.Mod g q88) => have q109 := (fun (q106 : Tropic.Good q35 true true q88) => have q107 := (Tropic.Step.sign_zero q35 q88 (@And.left _ _
     (@And.right _ _ (spec q87))) q106 :); (Tropic.Step.cmp_z q35 (Scale.v g) q88 q36 q86 q107 :) :); have q111 := (fun (q89 : ¬Tropic.Cmp q35 q40 q88 q36) => have q98 := (Tropic.Lin.ofSmall q35 q93 true q88 true q36 (Tropic.Pack.spot
     (Nat.pow 15 0)) (Tropic.spot_intro q35 q93 0 q36 15 rfl rfl) q89 :); have q99 := (@Tropic.Lin.plus.{0} q35 q93 true q88 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))
     (Tropic.Lin.ofZero _ _ true q88 _ q97) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q98 :); (Tropic.Lin.finish q35 q93 true q88 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q35 _ 1 q88 15 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q105) 0 (@Tropic.checked q35 q93 _ 15 rfl rfl) q109 :) :);
     have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q35 q93 1 q88 15 rfl rfl) _ _ (Tropic.spot_intro q35 q93 0 q36 15 rfl rfl) (Classical.byContradiction q111) (Tropic.Step.cmp_z q35 (Scale.v g) q88 q36 q86)
     (Tropic.Mag.twoMark q35 (Scale.v g)) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q35 _ 0 q36 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 1 q88 15 rfl rfl) q86 q38 _ q112
     (@Tropic.checked q35 q93 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :) :); (Classical.byContradiction q114 :) :); have q116 := (@Plot.app _ _ _ _ _ _ _ _ q84 q115 (plot_proof q115) :); have q117 := (Plot.app q10
     (@legal_auto _ _ _ instAllLegalPin Pin.b q7) :); have q118 := (Plot.app (Plot.app (@Scale.legal_mul g q7) q116) q117 :); have q119 := (Plot.app (Plot.app (@Scale.legal_add g q7) q73) q118 :); have q129 := (fun (q120 : Obj.El q7.obj) =>
     have q128 := (fun (q121 : ShelfModel.Stage) => have q126 := (fun (q122 : ShelfModel.Sample → Distribution) (q123 : Rep q121 (q4 (ieval q8 q120)) q122) => have q124 := (Transfer.Prog.models_push _ q17 q6 _ (q4 (ieval q8 q120)) _ q122
     (@Transfer.Prog.models_empty q121) q123 :); have q125 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.c) _ q19 _ q124 (@Transfer.tr_std q121 Type ℝ) :); (Transfer.doneBase q121 _ q125 :) :); (Transfer.dischargeFixed _ _ _ _ _
     (@Transfer.tr_std q121 Type Distribution) q126 :) :); (Transfer.doneClose _ _ q128 :) :); have q130 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' g q7) (fun i => c (q4 (ieval q8 i)))
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q129 q27) :); have q161 : (∀ (q131 : Obj.El q7.obj), Scale.Mod g (c (q4 (ieval q8 q131)))) := (fun (q131 : Obj.El q7.obj) => let q133 := (q4 (ieval q8 q131) :); let q134 := (c q133 :);
     let q136 := (a q133 + b q133 :); let q137 := (q136 + q134 :); let q138 := (Tropic.Op.sub q35 q137 q36 :);
     let q139 : (Tropic.Basis q35) := { base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => q134) fun h => a q133)) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b q133) fun h => q136)
     (Tropic.fork q35 5 (fun h => q137) fun h => q138)) }; have q140 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q35 q139 4 q136 15 rfl rfl) _ _ (Tropic.spot_intro q35 q139 1 q134 15 rfl rfl) _ _
     (Tropic.spot_intro q35 q139 5 q137 15 rfl rfl) (@Eq.refl (Obj.El q19) q137) :); have q141 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q35 q139 6 q138 15 rfl rfl) _ _ (Tropic.spot_intro q35 q139 0 q36 15 rfl rfl) _ _
     (Tropic.spot_intro q35 q139 5 q137 15 rfl rfl) (Tropic.Op.subRow q35 q137 q36) :); have q142 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q140) _ q141 :); have q143 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _
     (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 4 _ 15 rfl rfl) rfl)) _ q142 :); have q146 := (Tropic.Lin.ofGood _ _ true q134 false _ _
     (Tropic.spot_intro q35 q139 2 (a q133) 15 rfl rfl) (And.left (spec q133)) :); have q147 := (Tropic.Lin.ofGood _ _ true q134 false _ _ (Tropic.spot_intro q35 q139 3 (b q133) 15 rfl rfl) (And.left (@And.right _ _ (spec q133))) :);
     have q148 := (@Iff.mp (q137 = 1) (Tropic.Good q35 false false q138) (Tropic.Op.eqSub q35 q137 q36) (@And.right _ _ (@And.right _ _ (@And.right _ _ (spec q133)))) :); have q149 := (Tropic.Lin.ofGood q35 q139 true q134 true q138
     (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q35 q139 6 q138 15 rfl rfl) (Tropic.Step.of_zero _ _ true q148) :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q147 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 6))) q149 :); have q151 := (Tropic.Lin.plus q35 q139 true q134 (Tropic.Pack.spot (Nat.pow 15 2)) q146 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q150 :);
     have q160 := (fun (q132 : ¬Scale.Mod g q134) => have q155 := (fun (q152 : Tropic.Good q35 true true q134) => have q153 := (Tropic.Step.sign_zero q35 q134 (@And.left _ _ (@And.right _ _ (@And.right _ _ (spec q133)))) q152 :);
     (Tropic.Step.cmp_z q35 (Scale.v g) q134 q36 q132 q153 :) :); have q157 := (fun (q135 : ¬Tropic.Cmp q35 q40 q134 q36) => have q144 := (Tropic.Lin.ofSmall q35 q139 true q134 true q36 (Tropic.Pack.spot (Nat.pow 15 0))
     (Tropic.spot_intro q35 q139 0 q36 15 rfl rfl) q135 :); have q145 := (@Tropic.Lin.plus.{0} q35 q139 true q134 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot
     (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))
     (Tropic.Lin.ofZero _ _ true q134 _ q143) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q144 :); (Tropic.Lin.finish q35 q139 true q134 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q35 _ 1 q134 15 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q151) 0 (@Tropic.checked q35 q139 _ 15 rfl rfl) q155 :) :);
     have q158 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q35 q139 1 q134 15 rfl rfl) _ _ (Tropic.spot_intro q35 q139 0 q36 15 rfl rfl) (Classical.byContradiction q157) (Tropic.Step.cmp_z q35 (Scale.v g) q134 q36 q132)
     (Tropic.Mag.twoMark q35 (Scale.v g)) :); have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q35 _ 0 q36 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 1 q134 15 rfl rfl) q132 q38 _ q158
     (@Tropic.checked q35 q139 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q159 :) :); (Classical.byContradiction q160 :) :); have q162 := (@Plot.app _ _ _ _ _ _ _ _ q130 q161 (plot_proof q161) :); have q163 := (Plot.app q10
     (@legal_auto _ _ _ instAllLegalPin Pin.c q7) :); have q164 := (Plot.app (Plot.app (@Scale.legal_mul g q7) q162) q163 :); (Plot.app (Plot.app (@Scale.legal_add g q7) q119) q164 :) :); have q200 := (fun (q167 : Obj.El q2.obj) =>
     have q170 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a (q4 q167)) fun h => b (q4 q167))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q167) + b
     (q4 q167)) fun h => c (q4 q167)) (Tropic.fork q35 5 (fun h => a (q4 q167) + b (q4 q167) + c (q4 q167)) fun h => Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c (q4 q167)) q36)) }) 3 (a (q4 q167) + b (q4 q167)) 15 rfl rfl :);
     have q171 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a (q4 q167)) fun h => b (q4 q167))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q167) + b
     (q4 q167)) fun h => c (q4 q167)) (Tropic.fork q35 5 (fun h => a (q4 q167) + b (q4 q167) + c (q4 q167)) fun h => Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c (q4 q167)) q36)) }) 4 (c (q4 q167)) 15 rfl rfl :);
     have q172 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a (q4 q167)) fun h => b (q4 q167))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q167) + b
     (q4 q167)) fun h => c (q4 q167)) (Tropic.fork q35 5 (fun h => a (q4 q167) + b (q4 q167) + c (q4 q167)) fun h => Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c (q4 q167)) q36)) }) 5 (a (q4 q167) + b (q4 q167) + c
     (q4 q167)) 15 rfl rfl :); have q173 := (@Eq.refl (Obj.El q19) (a (q4 q167) + b (q4 q167) + c (q4 q167)) :); have q174 := (Tropic.Lin.radd _ _ _ _ q170 _ _ q171 _ _ q172 q173 :); have q175 := (Tropic.Lin.radd _ _ _ _
     (@Tropic.spot_intro q35 _ 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 0 q36 15 rfl rfl) _ _ q172 (@Tropic.Op.subRow q35 _ q36) :); have q176 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q174) _ q175 :);
     have q177 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _ (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 2 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro q35 _ 3 _ 15 rfl rfl) rfl)) _ q176 :); have q178 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a (q4 q167)) fun h => b (q4 q167))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q167) + b (q4 q167)) fun h => c (q4 q167))
     (Tropic.fork q35 5 (fun h => a (q4 q167) + b (q4 q167) + c (q4 q167)) fun h => Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c (q4 q167)) q36)) }) 0 q36 15 rfl rfl :); have q180 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a (q4 q167)) fun h => b (q4 q167))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q167) + b (q4 q167)) fun h => c (q4 q167))
     (Tropic.fork q35 5 (fun h => a (q4 q167) + b (q4 q167) + c (q4 q167)) fun h => Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c (q4 q167)) q36)) }) 2 (b (q4 q167)) 15 rfl rfl :); have q181 := (Tropic.Lin.ofGood _ _ true (a
     (q4 q167)) false _ _ q180 (And.left (And.right (spec (q4 q167)))) :); have q182 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q35 _ q36) (@And.right _ _ (@And.right _ _ (And.right (spec (q4 q167)))))) :);
     have q183 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a (q4 q167)) fun h => b (q4 q167))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q167) + b
     (q4 q167)) fun h => c (q4 q167)) (Tropic.fork q35 5 (fun h => a (q4 q167) + b (q4 q167) + c (q4 q167)) fun h => Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c (q4 q167)) q36)) }) 6 (Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c
     (q4 q167)) q36) 15 rfl rfl :); have q184 := (Tropic.Lin.ofGood _ _ _ (a (q4 q167)) _ _ _ q183 q182 :); have q185 := (Tropic.Lin.ofGood _ _ true (a (q4 q167)) false _ _ q171 (@And.left _ _ (@And.right _ _ (And.right (spec
     (q4 q167))))) :); have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q185 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q184 :); have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 15 2)) q181 _ q186 :); have q195 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a (q4 q167)) fun h => b (q4 q167))) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => a (q4 q167) + b (q4 q167)) fun h => c (q4 q167)) (Tropic.fork q35 5 (fun h => a (q4 q167) + b (q4 q167) + c (q4 q167)) fun h => Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c (q4 q167)) q36)) }) 1 (a
     (q4 q167)) 15 rfl rfl :); have q197 := (Tropic.checked q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a (q4 q167)) fun h => b (q4 q167))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h =>
     a (q4 q167) + b (q4 q167)) fun h => c (q4 q167)) (Tropic.fork q35 5 (fun h => a (q4 q167) + b (q4 q167) + c (q4 q167)) fun h => Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c (q4 q167)) q36)) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl :); have q199 := (fun
     (q168 : ¬Scale.Mod g (a (q4 q167))) => have q191 := (fun (q188 : Tropic.Good q35 true true (a (q4 q167))) => have q189 := (Tropic.Step.sign_zero q35 (a (q4 q167)) (@And.left _ _ (spec (q4 q167))) q188 :); (Tropic.Step.cmp_z q35
     (Scale.v g) (a (q4 q167)) q36 q168 q189 :) :); have q193 := (fun (q169 : ¬Tropic.Cmp q35 q40 (a (q4 q167)) q36) => have q179 := (Tropic.Lin.plus q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a (q4 q167)) fun h => b (q4 q167))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q167) + b (q4 q167)) fun h => c (q4 q167))
     (Tropic.fork q35 5 (fun h => a (q4 q167) + b (q4 q167) + c (q4 q167)) fun h => Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c (q4 q167)) q36)) }) true (a (q4 q167)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (a (q4 q167)) _ q177) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q178 q169) :); (Tropic.Lin.finish q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => a (q4 q167)) fun h => b (q4 q167))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q167) + b (q4 q167)) fun h => c (q4 q167))
     (Tropic.fork q35 5 (fun h => a (q4 q167) + b (q4 q167) + c (q4 q167)) fun h => Tropic.Op.sub q35 (a (q4 q167) + b (q4 q167) + c (q4 q167)) q36)) }) true (a (q4 q167)) true (Tropic.Pack.spot (Nat.pow 15 1))
     (@Tropic.spot_intro q35 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q179 _ q187) 0
     (@Tropic.checked q35 _ _ 15 rfl rfl) q191 :) :); have q194 := (Tropic.Step.cmp_z q35 (Scale.v g) (a (q4 q167)) q36 q168 :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ q195 _ _ q178 (Classical.byContradiction q193) q194
     (Tropic.Mag.twoMark q35 (Scale.v g)) :); have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ q178 _ _ q195 q168 q38 _ q196 q197 :); (Tropic.Mag.finish _ _ q198 :) :); (Classical.byContradiction q199 :) :); have q235 := (fun
     (q201 : Obj.El q2.obj) => have q204 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b (q4 q201)) fun h => a (q4 q201))) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => a (q4 q201) + b (q4 q201)) fun h => c (q4 q201)) (Tropic.fork q35 5 (fun h => a (q4 q201) + b (q4 q201) + c (q4 q201)) fun h => Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36)) }) 3 (a (q4 q201) + b
     (q4 q201)) 15 rfl rfl :); have q205 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b (q4 q201)) fun h => a (q4 q201))) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => a (q4 q201) + b (q4 q201)) fun h => c (q4 q201)) (Tropic.fork q35 5 (fun h => a (q4 q201) + b (q4 q201) + c (q4 q201)) fun h => Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36)) }) 4 (c
     (q4 q201)) 15 rfl rfl :); have q206 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b (q4 q201)) fun h => a (q4 q201))) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => a (q4 q201) + b (q4 q201)) fun h => c (q4 q201)) (Tropic.fork q35 5 (fun h => a (q4 q201) + b (q4 q201) + c (q4 q201)) fun h => Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36)) }) 5 (a (q4 q201) + b
     (q4 q201) + c (q4 q201)) 15 rfl rfl :); have q207 := (@Eq.refl (Obj.El q19) (a (q4 q201) + b (q4 q201) + c (q4 q201)) :); have q208 := (Tropic.Lin.radd _ _ _ _ q204 _ _ q205 _ _ q206 q207 :); have q209 := (Tropic.Lin.radd _ _ _ _
     (@Tropic.spot_intro q35 _ 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 0 q36 15 rfl rfl) _ _ q206 (@Tropic.Op.subRow q35 _ q36) :); have q210 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q208) _ q209 :);
     have q211 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _ (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 1 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro q35 _ 3 _ 15 rfl rfl) rfl)) _ q210 :); have q212 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b (q4 q201)) fun h => a (q4 q201))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q201) + b (q4 q201)) fun h => c (q4 q201))
     (Tropic.fork q35 5 (fun h => a (q4 q201) + b (q4 q201) + c (q4 q201)) fun h => Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36)) }) 0 q36 15 rfl rfl :); have q214 := (And.left (And.right (And.right (spec
     (q4 q201)))) :); have q215 := (Tropic.Lin.ofGood _ _ true (b (q4 q201)) false _ _ q205 q214 :); have q216 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b (q4 q201)) fun h => a (q4 q201))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q201) + b (q4 q201)) fun h => c (q4 q201))
     (Tropic.fork q35 5 (fun h => a (q4 q201) + b (q4 q201) + c (q4 q201)) fun h => Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36)) }) 6 (Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36) 15 rfl rfl :);
     have q217 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q35 _ q36) (@And.right _ _ (And.right (And.right (spec (q4 q201)))))) :); have q218 := (Tropic.Lin.ofGood _ _ _ (b (q4 q201)) _ _ _ q216 q217 :);
     have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q215 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q218 :); have q220 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b (q4 q201)) fun h => a (q4 q201))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q201) + b (q4 q201)) fun h => c (q4 q201))
     (Tropic.fork q35 5 (fun h => a (q4 q201) + b (q4 q201) + c (q4 q201)) fun h => Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36)) }) 2 (a (q4 q201)) 15 rfl rfl :); have q221 := (Tropic.Lin.ofGood _ _ true (b
     (q4 q201)) false _ _ q220 (And.left (spec (q4 q201))) :); have q222 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q221 _ q219 :); have q230 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b (q4 q201)) fun h => a (q4 q201))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q201) + b (q4 q201)) fun h => c (q4 q201))
     (Tropic.fork q35 5 (fun h => a (q4 q201) + b (q4 q201) + c (q4 q201)) fun h => Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36)) }) 1 (b (q4 q201)) 15 rfl rfl :); have q232 := (Tropic.checked q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b (q4 q201)) fun h => a (q4 q201))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q201) + b (q4 q201)) fun h => c (q4 q201))
     (Tropic.fork q35 5 (fun h => a (q4 q201) + b (q4 q201) + c (q4 q201)) fun h => Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl :); have q234 := (fun (q202 : ¬Scale.Mod g (b (q4 q201))) => have q226 := (fun
     (q223 : Tropic.Good q35 true true (b (q4 q201))) => have q224 := (Tropic.Step.sign_zero q35 (b (q4 q201)) (@And.left _ _ (And.right (spec (q4 q201)))) q223 :); (Tropic.Step.cmp_z q35 (Scale.v g) (b (q4 q201)) q36 q202 q224 :) :);
     have q228 := (fun (q203 : ¬Tropic.Cmp q35 q40 (b (q4 q201)) q36) => have q213 := (Tropic.Lin.plus q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b (q4 q201)) fun h => a (q4 q201))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q201) + b (q4 q201)) fun h => c (q4 q201))
     (Tropic.fork q35 5 (fun h => a (q4 q201) + b (q4 q201) + c (q4 q201)) fun h => Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36)) }) true (b (q4 q201)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (b (q4 q201)) _ q211) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q212 q203) :); (Tropic.Lin.finish q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => b (q4 q201)) fun h => a (q4 q201))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => a (q4 q201) + b (q4 q201)) fun h => c (q4 q201))
     (Tropic.fork q35 5 (fun h => a (q4 q201) + b (q4 q201) + c (q4 q201)) fun h => Tropic.Op.sub q35 (a (q4 q201) + b (q4 q201) + c (q4 q201)) q36)) }) true (b (q4 q201)) true (Tropic.Pack.spot (Nat.pow 15 1))
     (@Tropic.spot_intro q35 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q213 _ q222) 0
     (@Tropic.checked q35 _ _ 15 rfl rfl) q226 :) :); have q229 := (Tropic.Step.cmp_z q35 (Scale.v g) (b (q4 q201)) q36 q202 :); have q231 := (Tropic.Mag.weak _ _ _ _ _ _ q230 _ _ q212 (Classical.byContradiction q228) q229
     (Tropic.Mag.twoMark q35 (Scale.v g)) :); have q233 := (Tropic.Mag.forceOut _ _ _ _ _ _ q212 _ _ q230 q202 q38 _ q231 q232 :); (Tropic.Mag.finish _ _ q233 :) :); (Classical.byContradiction q234 :) :); have q269 := (fun
     (q236 : Obj.El q2.obj) => have q239 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c (q4 q236)) fun h => a (q4 q236))) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => b (q4 q236)) fun h => a (q4 q236) + b (q4 q236)) (Tropic.fork q35 5 (fun h => a (q4 q236) + b (q4 q236) + c (q4 q236)) fun h => Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c (q4 q236)) q36)) }) 4 (a (q4 q236) + b
     (q4 q236)) 15 rfl rfl :); have q240 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c (q4 q236)) fun h => a (q4 q236))) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => b (q4 q236)) fun h => a (q4 q236) + b (q4 q236)) (Tropic.fork q35 5 (fun h => a (q4 q236) + b (q4 q236) + c (q4 q236)) fun h => Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c (q4 q236)) q36)) }) 1 (c
     (q4 q236)) 15 rfl rfl :); have q241 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c (q4 q236)) fun h => a (q4 q236))) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => b (q4 q236)) fun h => a (q4 q236) + b (q4 q236)) (Tropic.fork q35 5 (fun h => a (q4 q236) + b (q4 q236) + c (q4 q236)) fun h => Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c (q4 q236)) q36)) }) 5 (a (q4 q236) + b
     (q4 q236) + c (q4 q236)) 15 rfl rfl :); have q242 := (@Eq.refl (Obj.El q19) (a (q4 q236) + b (q4 q236) + c (q4 q236)) :); have q243 := (Tropic.Lin.radd _ _ _ _ q239 _ _ q240 _ _ q241 q242 :); have q244 := (Tropic.Lin.radd _ _ _ _
     (@Tropic.spot_intro q35 _ 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 0 q36 15 rfl rfl) _ _ q241 (@Tropic.Op.subRow q35 _ q36) :); have q245 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q243) _ q244 :);
     have q246 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _ (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 3 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro q35 _ 4 _ 15 rfl rfl) rfl)) _ q245 :); have q247 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c (q4 q236)) fun h => a (q4 q236))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b (q4 q236)) fun h => a (q4 q236) + b (q4 q236))
     (Tropic.fork q35 5 (fun h => a (q4 q236) + b (q4 q236) + c (q4 q236)) fun h => Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c (q4 q236)) q36)) }) 0 q36 15 rfl rfl :); have q249 := (Tropic.spot_intro q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c (q4 q236)) fun h => a (q4 q236))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b (q4 q236)) fun h => a (q4 q236) + b (q4 q236))
     (Tropic.fork q35 5 (fun h => a (q4 q236) + b (q4 q236) + c (q4 q236)) fun h => Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c (q4 q236)) q36)) }) 3 (b (q4 q236)) 15 rfl rfl :); have q250 := (Tropic.Lin.ofGood _ _ true (c
     (q4 q236)) false _ _ q249 (And.left (And.right (spec (q4 q236)))) :); have q251 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q35 _ q36) (@And.right _ _ (@And.right _ _ (And.right (spec (q4 q236)))))) :);
     have q252 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c (q4 q236)) fun h => a (q4 q236))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b (q4 q236)) fun h => a
     (q4 q236) + b (q4 q236)) (Tropic.fork q35 5 (fun h => a (q4 q236) + b (q4 q236) + c (q4 q236)) fun h => Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c (q4 q236)) q36)) }) 6 (Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c
     (q4 q236)) q36) 15 rfl rfl :); have q253 := (Tropic.Lin.ofGood _ _ _ (c (q4 q236)) _ _ _ q252 q251 :); have q254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q250 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 6))) q253 :); have q255 := (Tropic.spot_intro q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c (q4 q236)) fun h => a (q4 q236))) (Tropic.fork q35 4 (Tropic.fork q35 3
     (fun h => b (q4 q236)) fun h => a (q4 q236) + b (q4 q236)) (Tropic.fork q35 5 (fun h => a (q4 q236) + b (q4 q236) + c (q4 q236)) fun h => Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c (q4 q236)) q36)) }) 2 (a
     (q4 q236)) 15 rfl rfl :); have q256 := (Tropic.Lin.ofGood _ _ true (c (q4 q236)) false _ _ q255 (And.left (spec (q4 q236))) :); have q257 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q256 _ q254 :);
     have q266 := (Tropic.checked q35 ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c (q4 q236)) fun h => a (q4 q236))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b (q4 q236)) fun h => a
     (q4 q236) + b (q4 q236)) (Tropic.fork q35 5 (fun h => a (q4 q236) + b (q4 q236) + c (q4 q236)) fun h => Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c (q4 q236)) q36)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl :); have q268 := (fun (q237 : ¬Scale.Mod g (c
     (q4 q236))) => have q261 := (fun (q258 : Tropic.Good q35 true true (c (q4 q236))) => have q259 := (Tropic.Step.sign_zero q35 (c (q4 q236)) (@And.left _ _ (@And.right _ _ (And.right (spec (q4 q236))))) q258 :); (Tropic.Step.cmp_z q35
     (Scale.v g) (c (q4 q236)) q36 q237 q259 :) :); have q263 := (fun (q238 : ¬Tropic.Cmp q35 q40 (c (q4 q236)) q36) => have q248 := (Tropic.Lin.plus q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c (q4 q236)) fun h => a (q4 q236))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b (q4 q236)) fun h => a (q4 q236) + b (q4 q236))
     (Tropic.fork q35 5 (fun h => a (q4 q236) + b (q4 q236) + c (q4 q236)) fun h => Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c (q4 q236)) q36)) }) true (c (q4 q236)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (c (q4 q236)) _ q246) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q247 q238) :); (Tropic.Lin.finish q35
     ({ base := 15, env := Tropic.fork q35 2 (Tropic.fork q35 0 q41 (Tropic.fork q35 1 (fun h => c (q4 q236)) fun h => a (q4 q236))) (Tropic.fork q35 4 (Tropic.fork q35 3 (fun h => b (q4 q236)) fun h => a (q4 q236) + b (q4 q236))
     (Tropic.fork q35 5 (fun h => a (q4 q236) + b (q4 q236) + c (q4 q236)) fun h => Tropic.Op.sub q35 (a (q4 q236) + b (q4 q236) + c (q4 q236)) q36)) }) true (c (q4 q236)) true (Tropic.Pack.spot (Nat.pow 15 1))
     (@Tropic.spot_intro q35 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q248 _ q257) 0
     (@Tropic.checked q35 _ _ 15 rfl rfl) q261 :) :); have q264 := (Tropic.Step.cmp_z q35 (Scale.v g) (c (q4 q236)) q36 q237 :); have q265 := (Tropic.Mag.weak _ _ _ _ _ _ q240 _ _ q247 (Classical.byContradiction q263) q264
     (Tropic.Mag.twoMark q35 (Scale.v g)) :); have q267 := (Tropic.Mag.forceOut _ _ _ _ _ _ q247 _ _ q240 q237 q38 _ q265 q266 :); (Tropic.Mag.finish _ _ q267 :) :); (Classical.byContradiction q268 :) :); (@plot_fun q2 (fun i =>
     Pin → Scale.R g) (fun i x => Scale.R g) q12 q11 (fun i => instLawForallHom) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i f => Scale.res' g (a (q4 i)) (q200 i) * f Pin.a + Scale.res' g (b (q4 i))
     (q235 i) * f Pin.b + Scale.res' g (c (q4 i)) (q269 i) * f Pin.c) q166 :) :); (@plot_fun q1 (fun i => Weights) (fun i x => (Pin → Scale.R g) → Scale.R g) (internalSpace Dyn) (Space.hom q12 q11) (fun i => instLawElInternalSpaceDyn q6)
                                                                                     (fun i x => instLawForallHom) (fun i w f => Scale.res' g (a w) (q306 w) * f Pin.a + Scale.res' g (b w) (q341 w) * f Pin.b + Scale.res' g (c w)
                                                                                     (q375 w) * f Pin.c) q271 :))

set_option maxHeartbeats 4000000 in
theorem res_spec (g : Scale) :
    0 ≤ g.res w.a ∧ 0 ≤ g.res w.b ∧ 0 ≤ g.res w.c ∧
    g.res w.a + g.res w.b + g.res w.c = 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := Scale.res g (a w)
                                                 let q3 := Scale.res g (b w)
                                                 let q4 := Scale.res g (c w)
                                                 let q5 := q2 + q3 + q4
                                                 have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                 let q9 := Scale.R.val q2
                                                 let q10 := a w - q9
                                                 let q12 := Tropic.Step.one q8
                                                 let q13 := Scale.R.val q3
                                                 let q14 := b w - q13
                                                 let q15 := Scale.R.val q4
                                                 let q16 := Tropic.Op.sub q8 (Scale.R.val (q2 + q3) + q15) q12
                                                 let q17 := c w - q15
                                                 let q18 := @Scale.R.val g 0
                                                 let q19 := q18 - q15
                                                 let q20 := q18 - q13
                                                 let q21 := q18 - q9
                                                 let q22 : (Tropic.Basis q8) := { base := 33, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => a w)
                                                                                    (Tropic.fork q8 3 (fun h => q14) fun h => q13))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => b w) fun h => a w + b w) (Tropic.fork q8 7 (fun h => c w)
                                                                                    (Tropic.fork q8 8 (fun h => a w + b w + c w) fun h => Tropic.Op.sub q8 (a w + b w + c w) q12)))) (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10
                                                   (fun h => q12) fun h => q16) (Tropic.fork q8 12 (fun h => q9 + q13) (Tropic.fork q8 13 (fun h => q15) fun h => Scale.R.val (q2 + q3) + q15))) (Tropic.fork q8 16 (Tropic.fork q8 15 (fun h =>
                                                   q17) fun h => q19) (Tropic.fork q8 17 (fun h => Tropic.Step.zero q8) (Tropic.fork q8 18 (fun h => q20) fun h => q21)))) }
                                                 have q23 := Tropic.spot_intro q8 q22 6 (a w + b w) 33 rfl rfl
                                                 have q24 := Tropic.spot_intro q8 q22 8 (a w + b w + c w) 33 rfl rfl
                                                 have q25 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) _ _ q24 (@Eq.refl (Hy ℝ) (a w + b w + c w))
                                                 have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ q24 (@Tropic.Op.subRow q8 _ q12)
                                                 have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                                                 have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 2 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 5 _ 33 rfl rfl) _ _
                                                   (@Tropic.spot_intro q8 _ 6 _ 33 rfl rfl) rfl)) _ q27
                                                 let q30 := Tropic.Step.two q8
                                                 have q33 := fun (q31 : Tropic.Good q8 false false q12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q31)
                                                 have q39 := Tropic.Lin.ofGood _ _ true (a w) false _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@And.left _ _ (@And.right _ _ (@spec w)))
                                                 have q40 := And.left (@And.right _ _ (@And.right _ _ (@spec w)))
                                                 have q41 := Tropic.Lin.ofGood _ _ true (a w) false _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q40
                                                 have q42 := And.right (@And.right _ _ (@And.right _ _ (@spec w)))
                                                 have q43 := @Iff.mp (a w + b w + c w = 1) (Tropic.Good q8 false false (Tropic.Op.sub q8 (a w + b w + c w) q12)) (@Tropic.Op.eqSub q8 _ q12) q42
                                                 have q44 := Tropic.Lin.ofGood _ _ _ (a w) _ _ _ (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q43)
                                                 have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 7)) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q44
                                                 have q46 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 5)) q39 _ q45
                                                 have q51 := fun (q11 : ¬Tropic.Cmp q8 (Scale.v g) (a w) q12) => have q36 := (fun (q29 : Tropic.Cmp q8 q30 (a w) q12) => have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 2
                                                   (a w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q29 (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 (a w) 33 rfl rfl) q11 q33 _ q34 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :);
                                                   have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (a w) _ q28)
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q37 :); have q49 := (fun (q47 : Tropic.Good q8 true true (a w)) => have q48 := (Tropic.Step.sign_zero q8 (a w) (@And.left _ _
                                                   (@spec w)) q47 :); (Tropic.Step.cmp_z _ _ _ _ q11 q48 :) :); (Tropic.Lin.finish q8 q22 true (a w) true (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro q8 _ 2 _ 33 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                   (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7)))
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9))
                                                                                                                   (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.swap
                                                                                                                   (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                   (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q46) 0
                                                                                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q49 :)
                                                 have q52 := Tropic.Op.impApp _ _ (@Scale.res_approx g (a w)) (Classical.byContradiction q51)
                                                 have q53 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q10) (@Iff.refl _) q52
                                                 have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q10 _ (@Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q9 _
                                                   (@Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 (a w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q9))) _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _
                                                   (Tropic.spot_intro q8 q22 2 (a w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _ q23 rfl))
                                                 have q57 := Tropic.Lin.ofZero _ _ true (b w) _ (Tropic.Lin.rzPlus _ _ _ q56 _ q27)
                                                 have q69 := Tropic.Lin.ofGood _ _ true (b w) false _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q40
                                                 have q70 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 7)) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (@Tropic.Lin.ofGood q8 q22 _ _ _ _ _
                                                   (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q43))
                                                 have q81 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13)))
                                                 have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 12 _ 33 rfl rfl) q15 _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _
                                                   (@Tropic.spot_intro q8 q22 14 _ 33 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q16 _ (@Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q12 _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 14 _ 33 rfl rfl) (@Tropic.Op.subRow q8 _ q12)))
                                                 have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q22 q9 _ (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _
                                                   (@Tropic.spot_intro q8 q22 12 _ 33 rfl rfl) rfl) _ q87
                                                 have q89 := Tropic.Lin.rzPlus _ _ _ q88 _ (Tropic.Lin.rzPlus _ _ _ q56 _ q27)
                                                 let q92 := Scale.R.val q5
                                                 let q93 := @Scale.R.val g 1
                                                 have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _
                                                   (Tropic.spot_intro q8 q22 2 (a w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _ q23 rfl))
                                                 have q97 := Tropic.Lin.ofZero _ _ true (c w) _ (Tropic.Lin.rzPlus _ _ _ q96 _ q27)
                                                 have q101 := Tropic.Lin.ofGood _ _ true (c w) false _ _ (Tropic.spot_intro q8 q22 2 (a w) 33 rfl rfl) (@And.left _ _ (@spec w))
                                                 have q104 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@And.left _ _ (@And.right _ _ (@spec w)))
                                                 have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q16 _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q12 _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 14 _ 33 rfl rfl) (@Tropic.Op.subRow q8 _ q12))) _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q10 _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 (a w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q9)))
                                                 have q125 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q22 _ (@Tropic.Lin.radd q8 q22 q9 _ (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 12 _ 33 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 12 _ 33 rfl rfl) q15 _
                                                   (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 14 _ 33 rfl rfl) rfl)) _ q124
                                                 have q126 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q17 _
                                                   (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) q15 _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q15)))
                                                 have q127 := Tropic.Lin.rzPlus _ _ _ q125 _ (Tropic.Lin.rzPlus _ _ _ q126 _ q28)
                                                 let q133 := q92 - q93
                                                 have q151 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13)))
                                                 have q168 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q8 q22 2 (a w) 33 rfl rfl) (@And.left _ _ (@spec w))
                                                 have q169 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q40
                                                 have q170 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 7)) q169 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (@Tropic.Lin.ofGood q8 q22 _ q14 _ _ _
                                                   (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q43))
                                                 have q171 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q168 _ q170
                                                 have q186 := Tropic.Lin.ofGood _ _ false q16 true _ _ (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) q43
                                                 have q199 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@And.left _ _ (@And.right _ _ (@spec w)))
                                                 have q201 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q40
                                                 have q202 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 7)) q201 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (@Tropic.Lin.ofGood q8 q22 _ q15 _ _ _
                                                   (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q43))
                                                 have q230 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q19 _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) q15 _
                                                   (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 17 _ 33 rfl rfl) (@Tropic.Op.subRow q8 _ q15)))
                                                 have q231 := Tropic.spot_intro q8 q22 17 (Tropic.Step.zero q8) 33 rfl rfl
                                                 have q232 := Tropic.Lin.ofGood _ _ false q19 true _ _ q231 rfl
                                                 have q269 := Tropic.Lin.ofGood _ _ true (c w) false _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@And.left _ _ (@And.right _ _ (@spec w)))
                                                 have q270 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 5)) q269 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (@Tropic.Lin.ofGood q8 q22 _ _ _ _ _
                                                   (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q43))
                                                 have q271 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q101 _ q270
                                                 have q276 := fun (q263 : ¬Tropic.Cmp q8 (Scale.v g) (c w) q12) => have q266 := (fun (q264 : Tropic.Cmp q8 q30 (c w) q12) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q8 q22 _ _ q12 _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q263 q33 _ (@Tropic.Mag.weak q8 q22 _ q30 _ _ (Tropic.spot_intro q8 q22 7
                                                   (c w) 33 rfl rfl) q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q264 (@Tropic.Step.cmp_z q8 _ _ q12 q263) (Tropic.Mag.twoMark q8 (Scale.v g)))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl)) :); have q267 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q266 :); have q268 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q8 q22 _ _ _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q267 :); have q274 := (fun (q272 : Tropic.Good q8 true true (c w)) =>
                                                   Tropic.Step.cmp_z _ _ _ _ q263 (Tropic.Step.sign_zero q8 (c w) q40 q272) :);
                                                   (Tropic.Lin.finish q8 q22 true (c w) true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q268 _ q271) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q274 :)
                                                 have q277 := Tropic.Op.impApp _ _ (@Scale.res_approx g (c w)) (Classical.byContradiction q276)
                                                 have q278 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q17) (@Iff.refl _) q277
                                                 have q374 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))
                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) 1))) 33 rfl rfl
                                                 have q440 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot
                                                   (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 13))))
                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) 1))) 33 rfl rfl
                                                 have q454 := Tropic.Lin.ofZero _ _ false q20 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q20 _ (Tropic.spot_intro q8 q22 18 q20 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ q231 (@Tropic.Op.subRow q8 _ q13)))
                                                 have q455 := Tropic.Lin.ofGood _ _ false q20 true _ _ q231 rfl
                                                 have q873 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 4))))
                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18))) 1))) 33 rfl rfl
                                                 have q939 := Tropic.Lin.ofZero _ _ false q21 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q21 _ (Tropic.spot_intro q8 q22 19 q21 33 rfl rfl) q9 _
                                                   (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) _ _ q231 (@Tropic.Op.subRow q8 _ q9)))
                                                 have q940 := Tropic.Lin.ofGood _ _ false q21 true _ _ q231 rfl
                                                 have q951 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q8 q22 2 (a w) 33 rfl rfl) (@And.left _ _ (@spec w))
                                                 have q953 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 (a w) 33 rfl rfl)
                                                   (Tropic.Op.subRow q8 (a w) q9)
                                                 have q1367 := fun (q1 : ¬(0 ≤ q2 ∧ 0 ≤ q3 ∧ 0 ≤ q4 ∧ q5 = 1)) => have q517 := (fun (q54 : Tropic.Good q8 false false q9) => have q62 := (Tropic.Lin.ofGood _ _ _ (b w) _ _ _
                                                   (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) (Tropic.Step.of_zero q8 q9 false q54) :); have q77 := (fun (q55 : ¬Tropic.Cmp q8 (Scale.v g) (b w) q12) => have q60 := (fun
                                                   (q58 : Tropic.Cmp q8 q30 (b w) q12) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q8 q22 _ _ q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5
                                                   (b w) 33 rfl rfl) q55 q33 _ (@Tropic.Mag.weak q8 q22 _ q30 _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q58
                                                   (@Tropic.Step.cmp_z q8 _ _ q12 q55) (Tropic.Mag.twoMark q8 (Scale.v g))) (@Tropic.checked q8 q22 _ 33 rfl rfl)) :); have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q60 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q61 (Tropic.Pack.spot (Nat.pow 33 1)) q62 :);
                                                   have q67 := (fun (q64 : Tropic.Promo q8 false (b w) q10) => have q65 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q64) (Tropic.Step.cmp_z _ _ _ _ q55) :);
                                                   have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 q65 _ (@Tropic.Mag.plus q8 q22 _ _
                                                   (@Tropic.Mag.strong q8 q22 _ _ q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q55 q33) _ (@Tropic.Mag.weak q8 q22 _ q30 _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q64) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q8
                                                   (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q67 :);
                                                   have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) q68 _ q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q63) _ q71 :); have q75 := (fun
                                                   (q73 : Tropic.Good q8 true true (b w)) => have q74 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q73 :); (Tropic.Step.cmp_z _ _ _ _ q55 q74 :) :);
                                                   (Tropic.Lin.finish q8 q22 true (b w) true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q72 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q75 :) :);
                                                   have q78 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w)) (Classical.byContradiction q77) :); have q79 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q14) (@Iff.refl _) q78 :);
                                                   have q208 := (@Iff.mpr _ (Tropic.Good q8 true false q9) (@RTrop.le g 0 q2) (Tropic.Step.of_zero q8 q9 false q54) :); have q241 := (fun (q85 : Tropic.Good q8 false false q13) =>
                                                   have q90 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.of_zero q8 q13 true q85) :); have q99 := (Tropic.Lin.ofGood _ _ _ (c w) _ _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.of_zero q8 q13 false q85) :); have q103 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl)
                                                   (Tropic.Step.of_zero q8 q13 true q85) :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q103 (Tropic.Pack.spot (Nat.pow 33 5)) q104 :);
                                                   have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q14 _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q105 :); have q108 := (fun
                                                   (q102 : ¬Tropic.Good q8 true false q14) => Tropic.Lin.finish q8 q22 true q14 false (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 5)))) q106 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q102 :); have q109 := (Tropic.Lin.ofGood _ _ _
                                                   (c w) _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q108) :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q109 (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 9))) (@Tropic.Lin.ofGood q8 q22 _ _ _ _ _ (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q43)) :);
                                                   have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q101 _ q110 :); have q120 := (fun (q94 : ¬Tropic.Cmp q8 (Scale.v g) (c w) q12) => have q115 := (fun
                                                   (q113 : Tropic.Good q8 true true (c w)) => Tropic.Step.cmp_z _ _ _ _ q94 (Tropic.Step.sign_zero q8 (c w) q40 q113) :); have q117 := (fun (q95 : ¬Tropic.Cmp q8 q30 (c w) q12) =>
                                                   have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q95 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) q98 (Tropic.Pack.spot (Nat.pow 33 4)) q99 :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q97 _ q100) _ q111 :); (Tropic.Lin.finish q8 q22 true
                                                   (c w) true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q112 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q115 :) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q8
                                                   (Scale.v g)) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q94 q33 _ q118
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q121 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (c w)) (Classical.byContradiction q120) :);
                                                   have q122 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q17) (@Iff.refl _) q121 :); have q145 := (Tropic.Lin.ofGood _ _ _ (b w) _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl)
                                                   (Tropic.Step.of_zero q8 q13 true q85) :); have q152 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.of_zero q8 q13 false q85) :);
                                                   have q193 := (fun (q91 : ¬q92 = q93) => have q131 := (fun (q129 : Tropic.Good q8 false false q16) => q91 (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 _ q12) q129) :); have q135 := (fun
                                                   (q132 : ¬Tropic.Cmp q8 (Scale.v g) q12 q16) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q133) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap g q5 _) (@Iff.mpr _ _ (@Iff.refl _) q91))
                                                   (@Iff.mpr _ _ (@Iff.refl _) q132) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl)
                                                   (Classical.byContradiction q135) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q139 := (fun (q128 : Tropic.Cmp q8 q30 q16 q10) => have q137 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q128 q131 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q128 q131) _ (Tropic.Mag.plus _ _ _ _ q136 _ q137)
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q138 :) :); have q140 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q139 :);
                                                   have q141 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q127) (Tropic.Pack.spot (Nat.pow 33 0)) q140 :); have q183 := (fun (q142 : Tropic.Cmp q8 q30 q16 q14) =>
                                                   have q157 := (fun (q155 : Tropic.Good q8 true true q14) => have q156 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q108) q155 :);
                                                   (Tropic.Step.cmp_link _ _ _ _ q142 q131 q156 :) :); have q159 := (fun (q150 : ¬Tropic.Cmp q8 q30 q14 (b w)) => have q153 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q150 :); have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 4)) q152 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) q153 :); (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Lin.plus _ _ _ _ _ q151 _ q154) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q157 :) :);
                                                   have q162 := (fun (q149 : Tropic.Good q8 true true (b w)) => have q160 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q149 :); (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q159) (Tropic.Step.cmp_link _ _ _ _ q142 q131) q160 :) :); have q164 := (fun (q144 : ¬Tropic.Cmp q8 q30 (b w) q14) =>
                                                   have q146 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q144 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ _ _ (@Tropic.Lin.radd q8 q22 q14 _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q147 :);
                                                   (Tropic.Lin.finish q8 q22 true (b w) true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) q148 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q162 :) :); have q165 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q159) (Tropic.Step.cmp_link _ _ _ _ q142 q131) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q164) q165 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q176 := (fun (q167 : ¬Tropic.Cmp q8 q30 q14 q12) =>
                                                   have q172 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q167 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) q172 (Tropic.Pack.spot (Nat.pow 33 4)) q152 :); have q174 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q14 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q27)) _ q173 :);
                                                   (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q174 _ q171) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q157 :) :);
                                                   have q177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) (Classical.byContradiction q176)
                                                   (Tropic.Step.cmp_link _ _ _ _ q142 q131) (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q179 := (fun (q143 : ¬Tropic.Cmp q8 (Scale.v g) (b w) q12) =>
                                                   have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q143 q33 _ (Tropic.Mag.plus _ _ _ _ q166 _ q177)
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q178 :) :); have q180 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w)) (Classical.byContradiction q179) :);
                                                   have q181 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q14) (@Iff.refl _) q180 :); have q182 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q181 (Tropic.Step.cmp_link _ _ _ _ q142 q131) _ (@Tropic.Mag.plus q8 q22 _ _ q136 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q142 q131 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q182 :) :); have q184 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q183 :); have q190 := (fun
                                                   (q123 : ¬Tropic.Cmp q8 q30 q16 q17) => have q185 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) q123 :); have q187 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) q185 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q186 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q184 _ q187 :);
                                                   (Tropic.Lin.finish q8 q22 false q16 true (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 13)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                   (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q141 _ q188) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q131 :) :);
                                                   have q191 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190) q131 :); have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q122 q191 _ (@Tropic.Mag.plus q8 q22 _ _ q136 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q17 _
                                                   (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) (Classical.byContradiction q190) q131 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q192 :) :); have q194 := (@Iff.mp (q92 = q93) (Tropic.Good q8 false false q16) (@Tropic.Op.eqSub q8 _ q12) (Classical.byContradiction q193) :);
                                                   have q195 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Step.of_zero _ _ false q194) :); have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) q90 (Tropic.Pack.spot (Nat.pow 33 11)) q195 :); have q197 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q89) _ q196 :);
                                                   have q205 := (@Iff.mpr _ (Tropic.Good q8 true false q13) (@RTrop.le g 0 q3) (Tropic.Step.of_zero q8 q13 false q85) :); have q207 := (Iff.mpr (@RTrop.eq g q5 1)
                                                   (Classical.byContradiction q193) :); have q210 := (fun (q204 : Tropic.Good q8 true false q15) => have q206 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) q204 :);
                                                   have q209 := (And.intro q208 (And.intro q205 (And.intro q206 q207)) :); (q1 q209 :) :); have q212 := (fun (q86 : ¬Tropic.Promo q8 false q15 q10) =>
                                                   have q198 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q86 :); have q200 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) q198
                                                   (Tropic.Pack.spot (Nat.pow 33 5)) q199 :); have q203 := (Tropic.Lin.plus _ _ _ _ _ q197 _ (Tropic.Lin.plus _ _ _ _ _ q200 _ q202) :); (Tropic.Lin.finish q8 q22 true q15 false
                                                   (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q203 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q210 :) :);
                                                   have q213 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q212) :); have q217 := (fun (q214 : Tropic.Good q8 false false q15) => have q215 := (@Iff.mpr _
                                                   (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) (Tropic.Step.of_zero q8 q15 false q214) :); have q216 := (And.intro q208 (And.intro q205 (And.intro q215 q207)) :); (q1 q216 :) :);
                                                   have q223 := (fun (q219 : q18 = q15) => have q220 := (Tropic.Step.of_zero q8 q15 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q15) q219) :); have q221 := (@Iff.mpr _
                                                   (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) q220 :); have q222 := (And.intro q208 (And.intro q205 (And.intro q221 q207)) :); (q1 q222 :) :); have q224 := (Tropic.Op.impApp _ _
                                                   (@Scale.R.gap g 0 q4) (Iff.mpr (Iff.refl (¬q18 = q15)) q223) :); have q226 := (fun (q218 : ¬Tropic.Cmp q8 (Scale.v g) q12 q19) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q19) (@Iff.refl _) q224
                                                   (@Iff.mpr _ _ (@Iff.refl _) q218) :); have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl)
                                                   (Classical.byContradiction q226) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q228 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q213 q217 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q235 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q226) q33 :);
                                                   have q237 := (fun (q229 : ¬Tropic.Cmp q8 q30 q19 q15) => have q233 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q229 :);
                                                   have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) q232 (Tropic.Pack.spot (Nat.pow 33 13)) q233 :); (Tropic.Lin.finish q8 q22 false q19 true
                                                   (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16))
                                                   (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot
                                                   (Nat.pow 33 13)))) (Tropic.Lin.plus _ _ _ _ _ q230 _ q234) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q235 :) :); have q238 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Classical.byContradiction q237) q235 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q239 := (Tropic.Mag.plus _ _ _ _ q227 _ (Tropic.Mag.plus _ _ _ _ q228 _ q238) :); have q240 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ q30 _ _ q213 q217) _ q239 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q240 :) :);
                                                   have q446 := (fun (q314 : q18 = q13) => have q316 := (Tropic.Step.of_zero q8 q13 true (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q13) q314) :); have q317 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q316 :); have q322 := (Tropic.Step.of_zero q8 q13 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q13) q314) :); have q323 := (Tropic.Lin.ofGood _ _ _
                                                   (c w) _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q322 :); have q326 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q316 :);
                                                   have q327 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q326 (Tropic.Pack.spot (Nat.pow 33 5)) q104 :); have q328 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q8 q22 _ q14 _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q327 :); have q330 := (fun (q325 : ¬Tropic.Good q8 true false q14) => Tropic.Lin.finish q8 q22 true q14 false
                                                   (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 5)))) q328 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q325 :); have q331 := (Tropic.Lin.ofGood _ _ _ (c w) _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q330) :);
                                                   have q332 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q331 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (@Tropic.Lin.ofGood q8 q22 _ _ _ _ _
                                                   (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q43)) :); have q333 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q101 _ q332 :); have q342 := (fun
                                                   (q319 : ¬Tropic.Cmp q8 (Scale.v g) (c w) q12) => have q337 := (fun (q335 : Tropic.Good q8 true true (c w)) => Tropic.Step.cmp_z _ _ _ _ q319 (Tropic.Step.sign_zero q8 (c w) q40 q335) :);
                                                   have q339 := (fun (q320 : ¬Tropic.Cmp q8 q30 (c w) q12) => have q321 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q320 :);
                                                   have q324 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q321 (Tropic.Pack.spot (Nat.pow 33 4)) q323 :); have q334 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.plus _ _ _ _ _ q97 _ q324) _ q333 :); (Tropic.Lin.finish q8 q22 true (c w) true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
                                                   (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q334 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q337 :) :); have q340 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl)
                                                   (Classical.byContradiction q339) (Tropic.Step.cmp_z _ _ _ _ q319) (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q341 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q319 q33 _ q340 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q341 :) :);
                                                   have q343 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (c w)) (Classical.byContradiction q342) :); have q344 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q17) (@Iff.refl _) q343 :);
                                                   have q362 := (Tropic.Lin.ofGood _ _ _ (b w) _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q316 :); have q371 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q322 :); have q405 := (fun (q318 : ¬q92 = q93) => have q349 := (fun (q347 : Tropic.Good q8 false false q16) => q318 (@Iff.mpr _ _
                                                   (@Tropic.Op.eqSub q8 _ q12) q347) :); have q352 := (fun (q350 : ¬Tropic.Cmp q8 (Scale.v g) q12 q16) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q133) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                   (@Scale.R.gap g q5 _) (@Iff.mpr _ _ (@Iff.refl _) q318)) (@Iff.mpr _ _ (@Iff.refl _) q350) :); have q353 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Classical.byContradiction q352) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q356 := (fun (q346 : Tropic.Cmp q8 q30 q16 q10) =>
                                                   have q354 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q346 q349 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q355 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q346 q349) _
                                                   (Tropic.Mag.plus _ _ _ _ q353 _ q354) (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q355 :) :); have q357 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q356 :); have q358 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q127) (Tropic.Pack.spot (Nat.pow 33 0)) q357 :);
                                                   have q396 := (fun (q359 : Tropic.Cmp q8 q30 q16 q14) => have q370 := (fun (q368 : Tropic.Good q8 true true q14) => have q369 := (Tropic.Step.sign_zero _ _
                                                   (Classical.byContradiction q330) q368 :); (Tropic.Step.cmp_link _ _ _ _ q359 q349 q369 :) :); have q376 := (fun (q367 : ¬Tropic.Cmp q8 q30 q14 (b w)) =>
                                                   have q372 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q367 :); have q373 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 4)) q371
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) q372 :); (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Lin.plus _ _ _ _ _ q151 _ q373) 0 q374 q370 :) :);
                                                   have q379 := (fun (q366 : Tropic.Good q8 true true (b w)) => have q377 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q366 :); (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q376) (Tropic.Step.cmp_link _ _ _ _ q359 q349) q377 :) :); have q381 := (fun (q361 : ¬Tropic.Cmp q8 q30 (b w) q14) =>
                                                   have q363 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q361 :); have q364 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) q362 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q363 :); have q365 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ _ _ (@Tropic.Lin.radd q8 q22 q14 _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q364 :);
                                                   (Tropic.Lin.finish q8 q22 true (b w) true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) q365 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q379 :) :); have q382 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q376) (Tropic.Step.cmp_link _ _ _ _ q359 q349) :); have q383 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q381) q382 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q389 := (fun (q384 : ¬Tropic.Cmp q8 q30 q14 q12) =>
                                                   have q385 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q384 :); have q386 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) q385 (Tropic.Pack.spot (Nat.pow 33 4)) q371 :); have q387 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q14 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q27)) _ q386 :);
                                                   (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q387 _ q171) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q370 :) :);
                                                   have q390 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) (Classical.byContradiction q389)
                                                   (Tropic.Step.cmp_link _ _ _ _ q359 q349) (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q392 := (fun (q360 : ¬Tropic.Cmp q8 (Scale.v g) (b w) q12) =>
                                                   have q391 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q360 q33 _ (Tropic.Mag.plus _ _ _ _ q383 _ q390)
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q391 :) :); have q393 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w)) (Classical.byContradiction q392) :);
                                                   have q394 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q14) (@Iff.refl _) q393 :); have q395 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q394 (Tropic.Step.cmp_link _ _ _ _ q359 q349) _ (@Tropic.Mag.plus q8 q22 _ _ q353 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q359 q349 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q395 :) :); have q397 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q396 :); have q402 := (fun
                                                   (q345 : ¬Tropic.Cmp q8 q30 q16 q17) => have q398 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) q345 :); have q399 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) q398 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q186 :); have q400 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q397 _ q399 :);
                                                   (Tropic.Lin.finish q8 q22 false q16 true (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 13)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                   (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q358 _ q400) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q349 :) :);
                                                   have q403 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q402) q349 :); have q404 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q344 q403 _ (@Tropic.Mag.plus q8 q22 _ _ q353 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q17 _
                                                   (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) (Classical.byContradiction q402) q349 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q404 :) :); have q406 := (@Iff.mp (q92 = q93) (Tropic.Good q8 false false q16) (@Tropic.Op.eqSub q8 _ q12) (Classical.byContradiction q405) :);
                                                   have q407 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Step.of_zero _ _ false q406) :); have q408 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) q317 (Tropic.Pack.spot (Nat.pow 33 11)) q407 :); have q409 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q89) _ q408 :);
                                                   have q415 := (fun (q413 : Tropic.Good q8 true false q15) => have q414 := (And.intro q208 (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q3) q322) (@And.intro _ _ (@Iff.mpr _ _
                                                   (@RTrop.le g 0 q4) q413) (@Iff.mpr _ _ (@RTrop.eq g q5 1) (Classical.byContradiction q405)))) :); (q1 q414 :) :); have q417 := (fun (q315 : ¬Tropic.Promo q8 false q15 q10) =>
                                                   have q410 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q315 :); have q411 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) q410
                                                   (Tropic.Pack.spot (Nat.pow 33 5)) q199 :); have q412 := (Tropic.Lin.plus _ _ _ _ _ q409 _ (Tropic.Lin.plus _ _ _ _ _ q411 _ q202) :); (Tropic.Lin.finish q8 q22 true q15 false
                                                   (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q412 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q415 :) :);
                                                   have q418 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q417) :); have q420 := (@Iff.mpr _ (Tropic.Good q8 true false q13) (@RTrop.le g 0 q3) q322 :); have q422 := (Iff.mpr
                                                   (@RTrop.eq g q5 1) (Classical.byContradiction q405) :); have q424 := (fun (q419 : Tropic.Good q8 false false q15) => have q421 := (@Iff.mpr _ (Tropic.Good q8 true false q15)
                                                   (@RTrop.le g 0 q4) (Tropic.Step.of_zero q8 q15 false q419) :); have q423 := (And.intro q208 (And.intro q420 (And.intro q421 q422)) :); (q1 q423 :) :); have q430 := (fun
                                                   (q426 : q18 = q15) => have q427 := (Tropic.Step.of_zero q8 q15 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q15) q426) :); have q428 := (@Iff.mpr _ (Tropic.Good q8 true false q15)
                                                   (@RTrop.le g 0 q4) q427 :); have q429 := (And.intro q208 (And.intro q420 (And.intro q428 q422)) :); (q1 q429 :) :); have q431 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q4) (Iff.mpr
                                                   (Iff.refl (¬q18 = q15)) q430) :); have q433 := (fun (q425 : ¬Tropic.Cmp q8 (Scale.v g) q12 q19) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q19) (@Iff.refl _) q431 (@Iff.mpr _ _
                                                   (@Iff.refl _) q425) :); have q434 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl)
                                                   (Classical.byContradiction q433) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q435 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q418 q424 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q437 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q433) q33 :);
                                                   have q442 := (fun (q436 : ¬Tropic.Cmp q8 q30 q19 q15) => have q438 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q436 :);
                                                   have q439 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) q232 (Tropic.Pack.spot (Nat.pow 33 13)) q438 :); (Tropic.Lin.finish q8 q22 false q19 true
                                                   (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16))
                                                   (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot
                                                   (Nat.pow 33 13)))) (Tropic.Lin.plus _ _ _ _ _ q230 _ q439) 0 q440 q437 :) :); have q443 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Classical.byContradiction q442) q437 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q444 := (Tropic.Mag.plus _ _ _ _ q434 _
                                                   (Tropic.Mag.plus _ _ _ _ q435 _ q443) :); have q445 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53
                                                   (Tropic.Step.cmp_link _ q30 _ _ q418 q424) _ q444 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q445 :) :); have q447 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q3)
                                                   (Iff.mpr (Iff.refl (¬q18 = q13)) q446) :); have q449 := (fun (q313 : ¬Tropic.Cmp q8 (Scale.v g) q12 q20) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q20) (@Iff.refl _) q447 (@Iff.mpr _ _
                                                   (@Iff.refl _) q313) :); have q450 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 18 q20 33 rfl rfl)
                                                   (Classical.byContradiction q449) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q458 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q449) q33 :); have q460 := (fun
                                                   (q453 : ¬Tropic.Cmp q8 q30 q20 q13) => have q456 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q453 :); have q457 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) q455 (Tropic.Pack.spot (Nat.pow 33 4)) q456 :); (Tropic.Lin.finish q8 q22 false q20 true (Tropic.Pack.spot (Nat.pow 33 18))
                                                   (Tropic.spot_intro q8 q22 18 q20 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 4))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q454 _ q457) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q458 :) :); have q461 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 18 q20 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Classical.byContradiction q460) q458 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q509 := (fun (q82 : Tropic.Cmp q8 q30 q13 (b w)) =>
                                                   have q256 := (fun (q254 : Tropic.Good q8 true true (b w)) => have q255 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q254 :);
                                                   (Tropic.Step.cmp_link _ _ _ _ q82 q241 q255 :) :); have q258 := (fun (q83 : ¬Tropic.Cmp q8 (Scale.v g) (b w) q12) => have q244 := (fun (q84 : Tropic.Cmp q8 q30 (b w) q12) =>
                                                   have q242 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q84 (Tropic.Step.cmp_link _ _ _ _ q82 q241)
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5
                                                   (b w) 33 rfl rfl) q83 q33 _ q242 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q243 :) :); have q245 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q244 :); have q246 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q245 (Tropic.Pack.spot
                                                   (Nat.pow 33 1)) q62 :); have q250 := (fun (q247 : Tropic.Promo q8 false (b w) q10) => have q248 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q247)
                                                   (Tropic.Step.cmp_link _ _ _ _ q82 q241) :); have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 q248 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q83 q33) _ (@Tropic.Mag.weak q8 q22 _ q30 _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q247) (Tropic.Step.cmp_link _ _ _ _ q82 q241) (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q249 :) :); have q251 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q250 :); have q252 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 0)) q251 _ q70 :); have q253 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q246) _ q252 :); (Tropic.Lin.finish q8 q22 true (b w) true
                                                   (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q253 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q256 :) :); have q259 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w))
                                                   (Classical.byContradiction q258) :); have q260 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q14) (@Iff.refl _) q259 :); have q304 := (fun (q262 : ¬q92 = q93) => have q283 := (fun
                                                   (q281 : Tropic.Good q8 false false q16) => q262 (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 _ q12) q281) :); have q286 := (fun (q284 : ¬Tropic.Cmp q8 (Scale.v g) q12 q16) => @Iff.mp _ (¬¬Grow
                                                   (Scale.v g) 1 q133) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap g q5 _) (@Iff.mpr _ _ (@Iff.refl _) q262)) (@Iff.mpr _ _ (@Iff.refl _) q284) :);
                                                   have q287 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Classical.byContradiction q286) q33
                                                   (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q290 := (fun (q280 : Tropic.Cmp q8 q30 q16 q10) => have q288 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q280 q283 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q289 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q280 q283) _ (Tropic.Mag.plus _ _ _ _ q287 _ q288) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q289 :) :); have q291 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q290 :); have q292 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.ofZero _ _ false q16 _ q127) (Tropic.Pack.spot (Nat.pow 33 0)) q291 :); have q295 := (fun (q293 : Tropic.Cmp q8 q30 q16 q14) => Tropic.Mag.finish _ _
                                                   (@Tropic.Mag.forceOut q8 q22 _ _ q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q260 (@Tropic.Step.cmp_link q8 q30 q16 q14 q293 q283) _
                                                   (@Tropic.Mag.plus q8 q22 _ _ q287 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q293 q283
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl)) :); have q296 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q295 :);
                                                   have q301 := (fun (q279 : ¬Tropic.Cmp q8 q30 q16 q17) => have q297 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) q279 :);
                                                   have q298 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 15)) q297 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q186 :); have q299 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 3)) q296 _ q298 :); (Tropic.Lin.finish q8 q22 false q16 true (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15))
                                                   (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q292 _ q299) 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q283 :) :); have q302 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q301) q283 :); have q303 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q278 q302 _ (@Tropic.Mag.plus q8 q22 _ _ q287 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q17 _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) (Classical.byContradiction q301) q283 (Tropic.Mag.twoMark q8 (Scale.v g))))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q303 :) :); have q305 := (@Iff.mp (q92 = q93) (Tropic.Good q8 false false q16) (@Tropic.Op.eqSub q8 _ q12)
                                                   (Classical.byContradiction q304) :); have q306 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Step.of_zero _ _ false q305) :);
                                                   have q452 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q82 q241 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q464 := (fun (q311 : Tropic.Cmp q8 q30 (b w) q14) => have q312 := (Tropic.Step.cmp_link _ _ _ _ q311 (Tropic.Step.cmp_link _ _ _ _ q82 q241) :);
                                                   have q451 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q311 (Tropic.Step.cmp_link _ _ _ _ q82 q241)
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q462 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q450 _ q451) _ (Tropic.Mag.plus _ _ _ _ q452 _ q461) :);
                                                   have q463 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q260 q312 _ q462
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q463 :) :); have q465 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q464 :);
                                                   have q469 := (fun (q309 : ¬Tropic.Good q8 true false q13) => have q310 := (Tropic.Lin.ofGood _ _ true (b w) true _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl)
                                                   (Tropic.Step.sign_cover _ _ q309) :); have q466 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q310 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 3))) q465 :); have q467 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ _ _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q466 :); (Tropic.Lin.finish q8 q22 true (b w) true
                                                   (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 3))))) q467 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q256 :) :); have q470 := (@Iff.mpr _ (Tropic.Good q8 true false q13) (@RTrop.le g 0 q3) (Classical.byContradiction q469) :);
                                                   have q472 := (Iff.mpr (@RTrop.eq g q5 1) (Classical.byContradiction q304) :); have q474 := (fun (q308 : Tropic.Good q8 false false q15) => have q471 := (@Iff.mpr _
                                                   (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) (Tropic.Step.of_zero q8 q15 false q308) :); have q473 := (And.intro q208 (And.intro q470 (And.intro q471 q472)) :); (q1 q473 :) :);
                                                   have q481 := (fun (q477 : q18 = q15) => have q478 := (Tropic.Step.of_zero q8 q15 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q15) q477) :); have q479 := (@Iff.mpr _
                                                   (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) q478 :); have q480 := (And.intro q208 (And.intro q470 (And.intro q479 q472)) :); (q1 q480 :) :); have q482 := (Tropic.Op.impApp _ _
                                                   (@Scale.R.gap g 0 q4) (Iff.mpr (Iff.refl (¬q18 = q15)) q481) :); have q484 := (fun (q476 : ¬Tropic.Cmp q8 (Scale.v g) q12 q19) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q19) (@Iff.refl _) q482
                                                   (@Iff.mpr _ _ (@Iff.refl _) q476) :); have q485 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl)
                                                   (Classical.byContradiction q484) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q488 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q484) q33 :); have q492 := (fun
                                                   (q487 : ¬Tropic.Cmp q8 q30 q19 q15) => have q489 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q487 :); have q490 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) q232 (Tropic.Pack.spot (Nat.pow 33 13)) q489 :); (Tropic.Lin.finish q8 q22 false q19 true (Tropic.Pack.spot (Nat.pow 33 16))
                                                   (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 13)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 13))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q230 _ q490) 0 q440 q488 :) :); have q493 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Classical.byContradiction q492) q488 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q496 := (fun (q307 : Tropic.Promo q8 false q15 q10) =>
                                                   have q475 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q307) q474 :); have q486 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q307) q474 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q494 := (Tropic.Mag.plus _ _ _ _ q485 _
                                                   (Tropic.Mag.plus _ _ _ _ q486 _ q493) :); have q495 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 q475 _ q494 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q495 :) :); have q497 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q496 :); have q498 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 11)) q306 (Tropic.Pack.spot (Nat.pow 33 0)) q497 :);
                                                   have q499 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q15 _ (@Tropic.Lin.rzPlus q8 q22 _ q125 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q27))) _ q498 :); have q504 := (fun
                                                   (q502 : Tropic.Good q8 true false q15) => have q503 := (And.intro q208 (@And.intro _ _ q470 (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q4) q502) q472)) :); (q1 q503 :) :);
                                                   have q506 := (fun (q261 : ¬Tropic.Promo q8 false q15 q14) => have q500 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q261 :);
                                                   have q501 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q500 _ q202 :); (Tropic.Lin.finish q8 q22 true q15 false (Tropic.Pack.spot (Nat.pow 33 13))
                                                   (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12))
                                                   (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q499 _ q501) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q504 :) :); have q507 := (Tropic.Step.promo_cmp _ _ _ _
                                                   (Classical.byContradiction q506) :); have q508 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q260
                                                   (Tropic.Step.cmp_link _ q30 _ _ q507 q474) _ (@Tropic.Mag.plus q8 q22 _ _ q485 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q15 _
                                                   (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q507 q474 (Tropic.Mag.twoMark q8 (Scale.v g))) _ q493))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q508 :) :); have q510 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q509 :);
                                                   have q514 := (fun (q80 : ¬Tropic.Cmp q8 q30 q13 q14) => have q511 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q80 :);
                                                   have q512 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) q510 (Tropic.Pack.spot (Nat.pow 33 3)) q511 :); (Tropic.Lin.finish q8 q22 false q13 true
                                                   (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.spot
                                                   (Nat.pow 33 3)))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q512) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q241 :) :); have q515 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q514) q241 :); have q516 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q79 q515 _ (@Tropic.Mag.plus q8 q22 _ _ q450 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q514) q241 (Tropic.Mag.twoMark q8 (Scale.v g))) _ q461))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q516 :) :); have q932 := (fun (q520 : q18 = q9) => have q526 := (Tropic.Step.of_zero q8 q9 false (@Iff.mp _ _
                                                   (@Tropic.Op.eqZero q8 q9) q520) :); have q527 := (Tropic.Lin.ofGood _ _ _ (b w) _ _ _ (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) q526 :); have q540 := (fun (q521 : ¬Tropic.Cmp q8
                                                   (Scale.v g) (b w) q12) => have q524 := (fun (q522 : Tropic.Cmp q8 q30 (b w) q12) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q8 q22 _ _ q12 _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q521 q33 _ (@Tropic.Mag.weak q8 q22 _ q30 _ _ (Tropic.spot_intro q8 q22 5
                                                   (b w) 33 rfl rfl) q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q522 (@Tropic.Step.cmp_z q8 _ _ q12 q521) (Tropic.Mag.twoMark q8 (Scale.v g)))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl)) :); have q525 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q524 :); have q528 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q525 (Tropic.Pack.spot (Nat.pow 33 1)) q527 :); have q532 := (fun (q529 : Tropic.Promo q8 false (b w) q10) =>
                                                   have q530 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q529) (Tropic.Step.cmp_z _ _ _ _ q521) :); have q531 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 q530 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q12 _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q521 q33) _ (@Tropic.Mag.weak q8 q22 _ q30 _ _ (Tropic.spot_intro q8 q22 5
                                                   (b w) 33 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q529) (Tropic.Step.cmp_z _ _ _ _ q521) (Tropic.Mag.twoMark q8 (Scale.v g))))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q531 :) :); have q533 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q532 :);
                                                   have q534 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) q533 _ q70 :); have q535 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q528) _ q534 :);
                                                   have q538 := (fun (q536 : Tropic.Good q8 true true (b w)) => have q537 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q536 :);
                                                   (Tropic.Step.cmp_z _ _ _ _ q521 q537 :) :); (Tropic.Lin.finish q8 q22 true (b w) true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
                                                   (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q535 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q538 :) :); have q541 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w)) (Classical.byContradiction q540) :); have q542 := (@Iff.mp _ (¬Tropic.Cmp q8
                                                   (Scale.v g) q12 q14) (@Iff.refl _) q541 :); have q675 := (fun (q547 : Tropic.Good q8 false false q13) => have q549 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.of_zero q8 q13 true q547) :); have q554 := (Tropic.Lin.ofGood _ _ _ (c w) _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl)
                                                   (Tropic.Step.of_zero q8 q13 false q547) :); have q557 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.of_zero q8 q13 true q547) :);
                                                   have q558 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q557 (Tropic.Pack.spot (Nat.pow 33 5)) q104 :); have q559 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q8 q22 _ q14 _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q558 :); have q561 := (fun (q556 : ¬Tropic.Good q8 true false q14) => Tropic.Lin.finish q8 q22 true q14 false
                                                   (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 5)))) q559 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q556 :); have q562 := (Tropic.Lin.ofGood _ _ _ (c w) _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q561) :);
                                                   have q563 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q562 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (@Tropic.Lin.ofGood q8 q22 _ _ _ _ _
                                                   (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q43)) :); have q564 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q101 _ q563 :); have q573 := (fun
                                                   (q551 : ¬Tropic.Cmp q8 (Scale.v g) (c w) q12) => have q568 := (fun (q566 : Tropic.Good q8 true true (c w)) => Tropic.Step.cmp_z _ _ _ _ q551 (Tropic.Step.sign_zero q8 (c w) q40 q566) :);
                                                   have q570 := (fun (q552 : ¬Tropic.Cmp q8 q30 (c w) q12) => have q553 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q552 :);
                                                   have q555 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q553 (Tropic.Pack.spot (Nat.pow 33 4)) q554 :); have q565 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.plus _ _ _ _ _ q97 _ q555) _ q564 :); (Tropic.Lin.finish q8 q22 true (c w) true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
                                                   (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q565 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q568 :) :); have q571 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl)
                                                   (Classical.byContradiction q570) (Tropic.Step.cmp_z _ _ _ _ q551) (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q572 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q551 q33 _ q571 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q572 :) :);
                                                   have q574 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (c w)) (Classical.byContradiction q573) :); have q575 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q17) (@Iff.refl _) q574 :);
                                                   have q593 := (Tropic.Lin.ofGood _ _ _ (b w) _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.of_zero q8 q13 true q547) :); have q602 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.of_zero q8 q13 false q547) :); have q635 := (fun (q550 : ¬q92 = q93) => have q580 := (fun (q578 : Tropic.Good q8 false false q16) =>
                                                   q550 (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 _ q12) q578) :); have q583 := (fun (q581 : ¬Tropic.Cmp q8 (Scale.v g) q12 q16) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q133) (@Iff.refl _)
                                                   (@Tropic.Op.impApp _ _ (@Scale.R.gap g q5 _) (@Iff.mpr _ _ (@Iff.refl _) q550)) (@Iff.mpr _ _ (@Iff.refl _) q581) :); have q584 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Classical.byContradiction q583) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q587 := (fun
                                                   (q577 : Tropic.Cmp q8 q30 q16 q10) => have q585 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q577 q580
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q586 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53
                                                   (Tropic.Step.cmp_link _ _ _ _ q577 q580) _ (Tropic.Mag.plus _ _ _ _ q584 _ q585) (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q586 :) :);
                                                   have q588 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q587 :); have q589 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q127)
                                                   (Tropic.Pack.spot (Nat.pow 33 0)) q588 :); have q626 := (fun (q590 : Tropic.Cmp q8 q30 q16 q14) => have q601 := (fun (q599 : Tropic.Good q8 true true q14) =>
                                                   have q600 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q561) q599 :); (Tropic.Step.cmp_link _ _ _ _ q590 q580 q600 :) :); have q606 := (fun (q598 : ¬Tropic.Cmp q8 q30 q14
                                                   (b w)) => have q603 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q598 :); have q604 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                   (Nat.pow 33 4)) q602 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) q603 :); (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q151 _ q604) 0 q374 q601 :) :); have q609 := (fun (q597 : Tropic.Good q8 true true (b w)) => have q607 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _
                                                   (@And.right _ _ (@spec w))) q597 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q606) (Tropic.Step.cmp_link _ _ _ _ q590 q580) q607 :) :); have q611 := (fun
                                                   (q592 : ¬Tropic.Cmp q8 q30 (b w) q14) => have q594 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q592 :); have q595 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q593 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q594 :); have q596 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q8 q22 _ _ _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5
                                                   (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q595 :); (Tropic.Lin.finish q8 q22 true (b w) true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) q596 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q609 :) :);
                                                   have q612 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q606) (Tropic.Step.cmp_link _ _ _ _ q590 q580) :); have q613 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q611) q612 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q619 := (fun
                                                   (q614 : ¬Tropic.Cmp q8 q30 q14 q12) => have q615 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q614 :); have q616 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q615 (Tropic.Pack.spot (Nat.pow 33 4)) q602 :); have q617 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q14 _
                                                   (Tropic.Lin.rzPlus _ _ _ q96 _ q27)) _ q616 :); (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
                                                   (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q617 _ q171) 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q601 :) :); have q620 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl)
                                                   (Classical.byContradiction q619) (Tropic.Step.cmp_link _ _ _ _ q590 q580) (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q622 := (fun (q591 : ¬Tropic.Cmp q8 (Scale.v g) (b w) q12) =>
                                                   have q621 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q591 q33 _ (Tropic.Mag.plus _ _ _ _ q613 _ q620)
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q621 :) :); have q623 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w)) (Classical.byContradiction q622) :);
                                                   have q624 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q14) (@Iff.refl _) q623 :); have q625 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q624 (Tropic.Step.cmp_link _ _ _ _ q590 q580) _ (@Tropic.Mag.plus q8 q22 _ _ q584 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q590 q580 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q625 :) :); have q627 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q626 :); have q632 := (fun
                                                   (q576 : ¬Tropic.Cmp q8 q30 q16 q17) => have q628 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) q576 :); have q629 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) q628 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q186 :); have q630 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q627 _ q629 :);
                                                   (Tropic.Lin.finish q8 q22 false q16 true (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 13)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                   (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q589 _ q630) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q580 :) :);
                                                   have q633 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q632) q580 :); have q634 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q575 q633 _ (@Tropic.Mag.plus q8 q22 _ _ q584 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q17 _
                                                   (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) (Classical.byContradiction q632) q580 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q634 :) :); have q636 := (@Iff.mp (q92 = q93) (Tropic.Good q8 false false q16) (@Tropic.Op.eqSub q8 _ q12) (Classical.byContradiction q635) :);
                                                   have q637 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Step.of_zero _ _ false q636) :); have q638 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) q549 (Tropic.Pack.spot (Nat.pow 33 11)) q637 :); have q639 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q89) _ q638 :);
                                                   have q645 := (fun (q643 : Tropic.Good q8 true false q15) => have q644 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q526) (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q3)
                                                   (Tropic.Step.of_zero q8 q13 false q547)) (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q4) q643) (@Iff.mpr _ _ (@RTrop.eq g q5 1) (Classical.byContradiction q635)))) :); (q1 q644 :) :);
                                                   have q647 := (fun (q548 : ¬Tropic.Promo q8 false q15 q10) => have q640 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q548 :);
                                                   have q641 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) q640 (Tropic.Pack.spot (Nat.pow 33 5)) q199 :); have q642 := (Tropic.Lin.plus _ _ _ _ _ q639 _
                                                   (Tropic.Lin.plus _ _ _ _ _ q641 _ q202) :); (Tropic.Lin.finish q8 q22 true q15 false (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot
                                                   (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                   (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 11))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 9)))))) q642 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q645 :) :); have q648 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q647) :);
                                                   have q650 := (@Iff.mpr _ (Tropic.Good q8 true false q13) (@RTrop.le g 0 q3) (Tropic.Step.of_zero q8 q13 false q547) :); have q652 := (Iff.mpr (@RTrop.eq g q5 1)
                                                   (Classical.byContradiction q635) :); have q654 := (fun (q649 : Tropic.Good q8 false false q15) => have q651 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4)
                                                   (Tropic.Step.of_zero q8 q15 false q649) :); have q653 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q526) (And.intro q650 (And.intro q651 q652)) :); (q1 q653 :) :); have q660 := (fun
                                                   (q656 : q18 = q15) => have q657 := (Tropic.Step.of_zero q8 q15 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q15) q656) :); have q658 := (@Iff.mpr _ (Tropic.Good q8 true false q15)
                                                   (@RTrop.le g 0 q4) q657 :); have q659 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q526) (And.intro q650 (And.intro q658 q652)) :); (q1 q659 :) :); have q661 := (Tropic.Op.impApp _ _
                                                   (@Scale.R.gap g 0 q4) (Iff.mpr (Iff.refl (¬q18 = q15)) q660) :); have q663 := (fun (q655 : ¬Tropic.Cmp q8 (Scale.v g) q12 q19) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q19) (@Iff.refl _) q661
                                                   (@Iff.mpr _ _ (@Iff.refl _) q655) :); have q664 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl)
                                                   (Classical.byContradiction q663) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q665 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q648 q654 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q667 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q663) q33 :);
                                                   have q671 := (fun (q666 : ¬Tropic.Cmp q8 q30 q19 q15) => have q668 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q666 :);
                                                   have q669 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) q232 (Tropic.Pack.spot (Nat.pow 33 13)) q668 :); (Tropic.Lin.finish q8 q22 false q19 true
                                                   (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16))
                                                   (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot
                                                   (Nat.pow 33 13)))) (Tropic.Lin.plus _ _ _ _ _ q230 _ q669) 0 q440 q667 :) :); have q672 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Classical.byContradiction q671) q667 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q673 := (Tropic.Mag.plus _ _ _ _ q664 _
                                                   (Tropic.Mag.plus _ _ _ _ q665 _ q672) :); have q674 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53
                                                   (Tropic.Step.cmp_link _ q30 _ _ q648 q654) _ q673 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q674 :) :); have q862 := (fun (q732 : q18 = q13) =>
                                                   have q734 := (Tropic.Step.of_zero q8 q13 true (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q13) q732) :); have q735 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q734 :); have q740 := (Tropic.Step.of_zero q8 q13 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q13) q732) :); have q741 := (Tropic.Lin.ofGood _ _ _
                                                   (c w) _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q740 :); have q744 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q734 :);
                                                   have q745 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q744 (Tropic.Pack.spot (Nat.pow 33 5)) q104 :); have q746 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q8 q22 _ q14 _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q745 :); have q748 := (fun (q743 : ¬Tropic.Good q8 true false q14) => Tropic.Lin.finish q8 q22 true q14 false
                                                   (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 5)))) q746 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q743 :); have q749 := (Tropic.Lin.ofGood _ _ _ (c w) _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q748) :);
                                                   have q750 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q749 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (@Tropic.Lin.ofGood q8 q22 _ _ _ _ _
                                                   (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q43)) :); have q751 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q101 _ q750 :); have q760 := (fun
                                                   (q737 : ¬Tropic.Cmp q8 (Scale.v g) (c w) q12) => have q755 := (fun (q753 : Tropic.Good q8 true true (c w)) => Tropic.Step.cmp_z _ _ _ _ q737 (Tropic.Step.sign_zero q8 (c w) q40 q753) :);
                                                   have q757 := (fun (q738 : ¬Tropic.Cmp q8 q30 (c w) q12) => have q739 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q738 :);
                                                   have q742 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q739 (Tropic.Pack.spot (Nat.pow 33 4)) q741 :); have q752 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.plus _ _ _ _ _ q97 _ q742) _ q751 :); (Tropic.Lin.finish q8 q22 true (c w) true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
                                                   (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q752 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q755 :) :); have q758 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl)
                                                   (Classical.byContradiction q757) (Tropic.Step.cmp_z _ _ _ _ q737) (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q759 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q737 q33 _ q758 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q759 :) :);
                                                   have q761 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (c w)) (Classical.byContradiction q760) :); have q762 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q17) (@Iff.refl _) q761 :);
                                                   have q780 := (Tropic.Lin.ofGood _ _ _ (b w) _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q734 :); have q789 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q740 :); have q822 := (fun (q736 : ¬q92 = q93) => have q767 := (fun (q765 : Tropic.Good q8 false false q16) => q736 (@Iff.mpr _ _
                                                   (@Tropic.Op.eqSub q8 _ q12) q765) :); have q770 := (fun (q768 : ¬Tropic.Cmp q8 (Scale.v g) q12 q16) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q133) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                   (@Scale.R.gap g q5 _) (@Iff.mpr _ _ (@Iff.refl _) q736)) (@Iff.mpr _ _ (@Iff.refl _) q768) :); have q771 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Classical.byContradiction q770) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q774 := (fun (q764 : Tropic.Cmp q8 q30 q16 q10) =>
                                                   have q772 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q764 q767 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q773 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q764 q767) _
                                                   (Tropic.Mag.plus _ _ _ _ q771 _ q772) (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q773 :) :); have q775 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q774 :); have q776 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q127) (Tropic.Pack.spot (Nat.pow 33 0)) q775 :);
                                                   have q813 := (fun (q777 : Tropic.Cmp q8 q30 q16 q14) => have q788 := (fun (q786 : Tropic.Good q8 true true q14) => have q787 := (Tropic.Step.sign_zero _ _
                                                   (Classical.byContradiction q748) q786 :); (Tropic.Step.cmp_link _ _ _ _ q777 q767 q787 :) :); have q793 := (fun (q785 : ¬Tropic.Cmp q8 q30 q14 (b w)) =>
                                                   have q790 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q785 :); have q791 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 4)) q789
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) q790 :); (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Lin.plus _ _ _ _ _ q151 _ q791) 0 q374 q788 :) :);
                                                   have q796 := (fun (q784 : Tropic.Good q8 true true (b w)) => have q794 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q784 :); (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q793) (Tropic.Step.cmp_link _ _ _ _ q777 q767) q794 :) :); have q798 := (fun (q779 : ¬Tropic.Cmp q8 q30 (b w) q14) =>
                                                   have q781 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q779 :); have q782 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) q780 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q781 :); have q783 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ _ _ (@Tropic.Lin.radd q8 q22 q14 _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q782 :);
                                                   (Tropic.Lin.finish q8 q22 true (b w) true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) q783 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q796 :) :); have q799 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q793) (Tropic.Step.cmp_link _ _ _ _ q777 q767) :); have q800 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q798) q799 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q806 := (fun (q801 : ¬Tropic.Cmp q8 q30 q14 q12) =>
                                                   have q802 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q801 :); have q803 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) q802 (Tropic.Pack.spot (Nat.pow 33 4)) q789 :); have q804 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q14 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q27)) _ q803 :);
                                                   (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q804 _ q171) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q788 :) :);
                                                   have q807 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) (Classical.byContradiction q806)
                                                   (Tropic.Step.cmp_link _ _ _ _ q777 q767) (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q809 := (fun (q778 : ¬Tropic.Cmp q8 (Scale.v g) (b w) q12) =>
                                                   have q808 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q778 q33 _ (Tropic.Mag.plus _ _ _ _ q800 _ q807)
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q808 :) :); have q810 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w)) (Classical.byContradiction q809) :);
                                                   have q811 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q14) (@Iff.refl _) q810 :); have q812 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q811 (Tropic.Step.cmp_link _ _ _ _ q777 q767) _ (@Tropic.Mag.plus q8 q22 _ _ q771 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q777 q767 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q812 :) :); have q814 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q813 :); have q819 := (fun
                                                   (q763 : ¬Tropic.Cmp q8 q30 q16 q17) => have q815 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) q763 :); have q816 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) q815 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q186 :); have q817 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q814 _ q816 :);
                                                   (Tropic.Lin.finish q8 q22 false q16 true (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 13)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                   (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q776 _ q817) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q767 :) :);
                                                   have q820 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q819) q767 :); have q821 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q762 q820 _ (@Tropic.Mag.plus q8 q22 _ _ q771 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q17 _
                                                   (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) (Classical.byContradiction q819) q767 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q821 :) :); have q823 := (@Iff.mp (q92 = q93) (Tropic.Good q8 false false q16) (@Tropic.Op.eqSub q8 _ q12) (Classical.byContradiction q822) :);
                                                   have q824 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Step.of_zero _ _ false q823) :); have q825 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) q735 (Tropic.Pack.spot (Nat.pow 33 11)) q824 :); have q826 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q89) _ q825 :);
                                                   have q832 := (fun (q830 : Tropic.Good q8 true false q15) => have q831 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q526) (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q3) q740)
                                                   (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q4) q830) (@Iff.mpr _ _ (@RTrop.eq g q5 1) (Classical.byContradiction q822)))) :); (q1 q831 :) :); have q834 := (fun
                                                   (q733 : ¬Tropic.Promo q8 false q15 q10) => have q827 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q733 :); have q828 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 0)) q827 (Tropic.Pack.spot (Nat.pow 33 5)) q199 :); have q829 := (Tropic.Lin.plus _ _ _ _ _ q826 _ (Tropic.Lin.plus _ _ _ _ _ q828 _ q202) :);
                                                   (Tropic.Lin.finish q8 q22 true q15 false (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q829 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q832 :) :); have q835 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q834) :); have q837 := (@Iff.mpr _ (Tropic.Good q8 true false q13)
                                                   (@RTrop.le g 0 q3) q740 :); have q839 := (Iff.mpr (@RTrop.eq g q5 1) (Classical.byContradiction q822) :); have q841 := (fun (q836 : Tropic.Good q8 false false q15) =>
                                                   have q838 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) (Tropic.Step.of_zero q8 q15 false q836) :); have q840 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q526)
                                                   (And.intro q837 (And.intro q838 q839)) :); (q1 q840 :) :); have q847 := (fun (q843 : q18 = q15) => have q844 := (Tropic.Step.of_zero q8 q15 false (@Iff.mp _ _
                                                   (@Tropic.Op.eqZero q8 q15) q843) :); have q845 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) q844 :); have q846 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q526)
                                                   (And.intro q837 (And.intro q845 q839)) :); (q1 q846 :) :); have q848 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q4) (Iff.mpr (Iff.refl (¬q18 = q15)) q847) :); have q850 := (fun
                                                   (q842 : ¬Tropic.Cmp q8 (Scale.v g) q12 q19) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q19) (@Iff.refl _) q848 (@Iff.mpr _ _ (@Iff.refl _) q842) :); have q851 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) (Classical.byContradiction q850) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :);
                                                   have q852 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q835 q841 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q854 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q850) q33 :); have q858 := (fun (q853 : ¬Tropic.Cmp q8 q30 q19 q15) =>
                                                   have q855 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q853 :); have q856 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 17))) q232 (Tropic.Pack.spot (Nat.pow 33 13)) q855 :); (Tropic.Lin.finish q8 q22 false q19 true (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Lin.plus _ _ _ _ _ q230 _ q856) 0 q440 q854 :) :);
                                                   have q859 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Classical.byContradiction q858) q854
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q860 := (Tropic.Mag.plus _ _ _ _ q851 _ (Tropic.Mag.plus _ _ _ _ q852 _ q859) :); have q861 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ q30 _ _ q835 q841) _ q860 (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q861 :) :); have q863 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q3) (Iff.mpr (Iff.refl (¬q18 = q13)) q862) :); have q865 := (fun (q731 : ¬Tropic.Cmp q8
                                                   (Scale.v g) q12 q20) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q20) (@Iff.refl _) q863 (@Iff.mpr _ _ (@Iff.refl _) q731) :); have q866 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 18 q20 33 rfl rfl) (Classical.byContradiction q865) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :);
                                                   have q870 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q865) q33 :); have q875 := (fun (q869 : ¬Tropic.Cmp q8 q30 q20 q13) =>
                                                   have q871 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q869 :); have q872 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 17))) q455 (Tropic.Pack.spot (Nat.pow 33 4)) q871 :); (Tropic.Lin.finish q8 q22 false q20 true (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.spot_intro q8 q22 18 q20 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Lin.plus _ _ _ _ _ q454 _ q872) 0 q873 q870 :) :);
                                                   have q876 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 18 q20 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Classical.byContradiction q875) q870
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q924 := (fun (q544 : Tropic.Cmp q8 q30 q13 (b w)) => have q690 := (fun (q688 : Tropic.Good q8 true true (b w)) =>
                                                   have q689 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q688 :); (Tropic.Step.cmp_link _ _ _ _ q544 q675 q689 :) :); have q692 := (fun (q545 : ¬Tropic.Cmp q8
                                                   (Scale.v g) (b w) q12) => have q678 := (fun (q546 : Tropic.Cmp q8 q30 (b w) q12) => have q676 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q546 (Tropic.Step.cmp_link _ _ _ _ q544 q675) (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q677 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q545 q33 _ q676 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q677 :) :);
                                                   have q679 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q678 :); have q680 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) q679 (Tropic.Pack.spot (Nat.pow 33 1)) q527 :); have q684 := (fun (q681 : Tropic.Promo q8 false (b w) q10) => have q682 := (Tropic.Step.cmp_link _ q30 _ _
                                                   (Tropic.Step.promo_cmp _ _ _ _ q681) (Tropic.Step.cmp_link _ _ _ _ q544 q675) :); have q683 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 q682 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q545 q33) _ (@Tropic.Mag.weak q8 q22 _ q30 _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q681) (Tropic.Step.cmp_link _ _ _ _ q544 q675) (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q683 :) :); have q685 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q684 :); have q686 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 0)) q685 _ q70 :); have q687 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q680) _ q686 :); (Tropic.Lin.finish q8 q22 true (b w) true
                                                   (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q687 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q690 :) :); have q693 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w))
                                                   (Classical.byContradiction q692) :); have q694 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q14) (@Iff.refl _) q693 :); have q722 := (fun (q696 : ¬q92 = q93) => have q701 := (fun
                                                   (q699 : Tropic.Good q8 false false q16) => q696 (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 _ q12) q699) :); have q704 := (fun (q702 : ¬Tropic.Cmp q8 (Scale.v g) q12 q16) => @Iff.mp _ (¬¬Grow
                                                   (Scale.v g) 1 q133) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap g q5 _) (@Iff.mpr _ _ (@Iff.refl _) q696)) (@Iff.mpr _ _ (@Iff.refl _) q702) :);
                                                   have q705 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Classical.byContradiction q704) q33
                                                   (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q708 := (fun (q698 : Tropic.Cmp q8 q30 q16 q10) => have q706 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q698 q701 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q707 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q698 q701) _ (Tropic.Mag.plus _ _ _ _ q705 _ q706) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q707 :) :); have q709 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q708 :); have q710 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.ofZero _ _ false q16 _ q127) (Tropic.Pack.spot (Nat.pow 33 0)) q709 :); have q713 := (fun (q711 : Tropic.Cmp q8 q30 q16 q14) => Tropic.Mag.finish _ _
                                                   (@Tropic.Mag.forceOut q8 q22 _ _ q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q694 (@Tropic.Step.cmp_link q8 q30 q16 q14 q711 q701) _
                                                   (@Tropic.Mag.plus q8 q22 _ _ q705 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q711 q701
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl)) :); have q714 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q713 :);
                                                   have q719 := (fun (q697 : ¬Tropic.Cmp q8 q30 q16 q17) => have q715 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) q697 :);
                                                   have q716 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 15)) q715 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q186 :); have q717 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 3)) q714 _ q716 :); (Tropic.Lin.finish q8 q22 false q16 true (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15))
                                                   (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q710 _ q717) 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q701 :) :); have q720 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q719) q701 :); have q721 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q278 q720 _ (@Tropic.Mag.plus q8 q22 _ _ q705 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q17 _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) (Classical.byContradiction q719) q701 (Tropic.Mag.twoMark q8 (Scale.v g))))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q721 :) :); have q723 := (@Iff.mp (q92 = q93) (Tropic.Good q8 false false q16) (@Tropic.Op.eqSub q8 _ q12)
                                                   (Classical.byContradiction q722) :); have q724 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Step.of_zero _ _ false q723) :);
                                                   have q868 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q544 q675 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q879 := (fun (q729 : Tropic.Cmp q8 q30 (b w) q14) => have q730 := (Tropic.Step.cmp_link _ _ _ _ q729 (Tropic.Step.cmp_link _ _ _ _ q544 q675) :);
                                                   have q867 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q729 (Tropic.Step.cmp_link _ _ _ _ q544 q675)
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q877 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q866 _ q867) _ (Tropic.Mag.plus _ _ _ _ q868 _ q876) :);
                                                   have q878 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q694 q730 _ q877
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q878 :) :); have q880 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q879 :);
                                                   have q884 := (fun (q727 : ¬Tropic.Good q8 true false q13) => have q728 := (Tropic.Lin.ofGood _ _ true (b w) true _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl)
                                                   (Tropic.Step.sign_cover _ _ q727) :); have q881 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q728 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 3))) q880 :); have q882 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ _ _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q881 :); (Tropic.Lin.finish q8 q22 true (b w) true
                                                   (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 3))))) q882 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q690 :) :); have q885 := (@Iff.mpr _ (Tropic.Good q8 true false q13) (@RTrop.le g 0 q3) (Classical.byContradiction q884) :);
                                                   have q887 := (Iff.mpr (@RTrop.eq g q5 1) (Classical.byContradiction q722) :); have q889 := (fun (q726 : Tropic.Good q8 false false q15) => have q886 := (@Iff.mpr _
                                                   (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) (Tropic.Step.of_zero q8 q15 false q726) :); have q888 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q526) (And.intro q885
                                                   (And.intro q886 q887)) :); (q1 q888 :) :); have q896 := (fun (q892 : q18 = q15) => have q893 := (Tropic.Step.of_zero q8 q15 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q15) q892) :);
                                                   have q894 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) q893 :); have q895 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q526) (And.intro q885
                                                   (And.intro q894 q887)) :); (q1 q895 :) :); have q897 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q4) (Iff.mpr (Iff.refl (¬q18 = q15)) q896) :); have q899 := (fun (q891 : ¬Tropic.Cmp q8
                                                   (Scale.v g) q12 q19) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q19) (@Iff.refl _) q897 (@Iff.mpr _ _ (@Iff.refl _) q891) :); have q900 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) (Classical.byContradiction q899) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :);
                                                   have q903 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q899) q33 :); have q907 := (fun (q902 : ¬Tropic.Cmp q8 q30 q19 q15) =>
                                                   have q904 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q902 :); have q905 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 17))) q232 (Tropic.Pack.spot (Nat.pow 33 13)) q904 :); (Tropic.Lin.finish q8 q22 false q19 true (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Lin.plus _ _ _ _ _ q230 _ q905) 0 q440 q903 :) :);
                                                   have q908 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Classical.byContradiction q907) q903
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q911 := (fun (q725 : Tropic.Promo q8 false q15 q10) => have q890 := (Tropic.Step.cmp_link _ q30 _ _
                                                   (Tropic.Step.promo_cmp _ _ _ _ q725) q889 :); have q901 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q725) q889 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q909 := (Tropic.Mag.plus _ _ _ _ q900 _ (Tropic.Mag.plus _ _ _ _ q901 _ q908) :);
                                                   have q910 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 q890 _ q909
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q910 :) :); have q912 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q911 :);
                                                   have q913 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 11)) q724 (Tropic.Pack.spot (Nat.pow 33 0)) q912 :); have q914 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q8 q22 _ q15 _ (@Tropic.Lin.rzPlus q8 q22 _ q125 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q27))) _ q913 :); have q919 := (fun (q917 : Tropic.Good q8 true false q15) =>
                                                   have q918 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q526) (@And.intro _ _ q885 (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q4) q917) q887)) :); (q1 q918 :) :); have q921 := (fun
                                                   (q695 : ¬Tropic.Promo q8 false q15 q14) => have q915 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q695 :); have q916 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 3)) q915 _ q202 :); (Tropic.Lin.finish q8 q22 true q15 false (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
                                                   (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9))
                                                   (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 0))))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q914 _ q916) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q919 :) :); have q922 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q921) :);
                                                   have q923 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q694 (Tropic.Step.cmp_link _ q30 _ _ q922 q889) _
                                                   (@Tropic.Mag.plus q8 q22 _ _ q900 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q15 _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q14 _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q922 q889 (Tropic.Mag.twoMark q8 (Scale.v g))) _ q908)) (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q923 :) :);
                                                   have q925 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q924 :); have q929 := (fun (q543 : ¬Tropic.Cmp q8 q30 q13 q14) =>
                                                   have q926 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q543 :); have q927 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) q925 (Tropic.Pack.spot (Nat.pow 33 3)) q926 :); (Tropic.Lin.finish q8 q22 false q13 true (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q927) 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q675 :) :); have q930 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q929) q675 :); have q931 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q542 q930 _ (@Tropic.Mag.plus q8 q22 _ _ q866 _ (@Tropic.Mag.plus q8 q22 _ _
                                                   (@Tropic.Mag.weak q8 q22 _ q30 q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q929) q675
                                                   (Tropic.Mag.twoMark q8 (Scale.v g))) _ q876)) (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q931 :) :); have q933 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q2) (Iff.mpr
                                                   (Iff.refl (¬q18 = q9)) q932) :); have q935 := (fun (q519 : ¬Tropic.Cmp q8 (Scale.v g) q12 q21) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q21) (@Iff.refl _) q933 (@Iff.mpr _ _
                                                   (@Iff.refl _) q519) :); have q936 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 19 q21 33 rfl rfl)
                                                   (Classical.byContradiction q935) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q943 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q935) q33 :); have q945 := (fun
                                                   (q938 : ¬Tropic.Cmp q8 q30 q21 q9) => have q941 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) q938 :); have q942 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) q940 (Tropic.Pack.spot (Nat.pow 33 1)) q941 :); (Tropic.Lin.finish q8 q22 false q21 true (Tropic.Pack.spot (Nat.pow 33 19))
                                                   (Tropic.spot_intro q8 q22 19 q21 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 19)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 1))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q939 _ q942) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q943 :) :); have q946 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 19 q21 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) (Classical.byContradiction q945) q943 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q949 := (fun (q6 : Tropic.Promo q8 true q9 q10) =>
                                                   have q518 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q6) q517 :); have q937 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q6) q517 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q947 := (Tropic.Mag.plus _ _ _ _ q936 _
                                                   (Tropic.Mag.plus _ _ _ _ q937 _ q946) :); have q948 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q10 33 rfl rfl) _ _
                                                   (@Tropic.spot_intro q8 _ 10 _ 33 rfl rfl) q53 q518 _ q947 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q948 :) :); have q950 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q949 :); have q952 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q951 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 0))) q950 :); have q954 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q953) _ q952 :); have q1365 := (fun (q955 : Tropic.Good q8 true false q9) =>
                                                   have q961 := (Tropic.Lin.ofGood _ _ _ (b w) _ _ _ (Tropic.spot_intro q8 q22 1 q9 33 rfl rfl) q955 :); have q974 := (fun (q956 : ¬Tropic.Cmp q8 (Scale.v g) (b w) q12) => have q959 := (fun
                                                   (q957 : Tropic.Cmp q8 q30 (b w) q12) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q8 q22 _ _ q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5
                                                   (b w) 33 rfl rfl) q956 q33 _ (@Tropic.Mag.weak q8 q22 _ q30 _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q957
                                                   (@Tropic.Step.cmp_z q8 _ _ q12 q956) (Tropic.Mag.twoMark q8 (Scale.v g))) (@Tropic.checked q8 q22 _ 33 rfl rfl)) :); have q960 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q959 :); have q962 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q960 (Tropic.Pack.spot
                                                   (Nat.pow 33 1)) q961 :); have q966 := (fun (q963 : Tropic.Promo q8 false (b w) q10) => have q964 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q963)
                                                   (Tropic.Step.cmp_z _ _ _ _ q956) :); have q965 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 q964 _
                                                   (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q956 q33) _
                                                   (@Tropic.Mag.weak q8 q22 _ q30 _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q963)
                                                   (Tropic.Step.cmp_z _ _ _ _ q956) (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q965 :) :);
                                                   have q967 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q966 :); have q968 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) q967 _ q70 :);
                                                   have q969 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q962) _ q968 :); have q972 := (fun (q970 : Tropic.Good q8 true true (b w)) => have q971 := (Tropic.Step.sign_zero q8
                                                   (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q970 :); (Tropic.Step.cmp_z _ _ _ _ q956 q971 :) :); (Tropic.Lin.finish q8 q22 true (b w) true (Tropic.Pack.spot (Nat.pow 33 5))
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 9)))))) q969 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q972 :) :); have q975 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w)) (Classical.byContradiction q974) :);
                                                   have q976 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q14) (@Iff.refl _) q975 :); have q1109 := (fun (q981 : Tropic.Good q8 false false q13) =>
                                                   have q983 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.of_zero q8 q13 true q981) :); have q988 := (Tropic.Lin.ofGood _ _ _ (c w) _ _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.of_zero q8 q13 false q981) :); have q991 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl)
                                                   (Tropic.Step.of_zero q8 q13 true q981) :); have q992 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q991 (Tropic.Pack.spot (Nat.pow 33 5)) q104 :);
                                                   have q993 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q14 _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q992 :); have q995 := (fun
                                                   (q990 : ¬Tropic.Good q8 true false q14) => Tropic.Lin.finish q8 q22 true q14 false (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 5)))) q993 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q990 :); have q996 := (Tropic.Lin.ofGood _ _ _
                                                   (c w) _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q995) :); have q997 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q996 (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 9))) (@Tropic.Lin.ofGood q8 q22 _ _ _ _ _ (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q43)) :);
                                                   have q998 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q101 _ q997 :); have q1007 := (fun (q985 : ¬Tropic.Cmp q8 (Scale.v g) (c w) q12) => have q1002 := (fun
                                                   (q1000 : Tropic.Good q8 true true (c w)) => Tropic.Step.cmp_z _ _ _ _ q985 (Tropic.Step.sign_zero q8 (c w) q40 q1000) :); have q1004 := (fun (q986 : ¬Tropic.Cmp q8 q30 (c w) q12) =>
                                                   have q987 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q986 :); have q989 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) q987 (Tropic.Pack.spot (Nat.pow 33 4)) q988 :); have q999 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q97 _ q989) _ q998 :); (Tropic.Lin.finish q8 q22 true
                                                   (c w) true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q999 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1002 :) :); have q1005 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) (Classical.byContradiction q1004) (Tropic.Step.cmp_z _ _ _ _ q985) (Tropic.Mag.twoMark q8
                                                   (Scale.v g)) :); have q1006 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q985 q33 _ q1005
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1006 :) :); have q1008 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (c w)) (Classical.byContradiction q1007) :);
                                                   have q1009 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q17) (@Iff.refl _) q1008 :); have q1027 := (Tropic.Lin.ofGood _ _ _ (b w) _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl)
                                                   (Tropic.Step.of_zero q8 q13 true q981) :); have q1036 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.of_zero q8 q13 false q981) :);
                                                   have q1069 := (fun (q984 : ¬q92 = q93) => have q1014 := (fun (q1012 : Tropic.Good q8 false false q16) => q984 (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 _ q12) q1012) :); have q1017 := (fun
                                                   (q1015 : ¬Tropic.Cmp q8 (Scale.v g) q12 q16) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q133) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap g q5 _) (@Iff.mpr _ _ (@Iff.refl _) q984))
                                                   (@Iff.mpr _ _ (@Iff.refl _) q1015) :); have q1018 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl)
                                                   (Classical.byContradiction q1017) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q1021 := (fun (q1011 : Tropic.Cmp q8 q30 q16 q10) => have q1019 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1011 q1014 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q1020 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q1011 q1014) _
                                                   (Tropic.Mag.plus _ _ _ _ q1018 _ q1019) (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1020 :) :); have q1022 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1021 :); have q1023 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q127) (Tropic.Pack.spot (Nat.pow 33 0)) q1022 :);
                                                   have q1060 := (fun (q1024 : Tropic.Cmp q8 q30 q16 q14) => have q1035 := (fun (q1033 : Tropic.Good q8 true true q14) => have q1034 := (Tropic.Step.sign_zero _ _
                                                   (Classical.byContradiction q995) q1033 :); (Tropic.Step.cmp_link _ _ _ _ q1024 q1014 q1034 :) :); have q1040 := (fun (q1032 : ¬Tropic.Cmp q8 q30 q14 (b w)) =>
                                                   have q1037 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q1032 :); have q1038 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 4)) q1036
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) q1037 :); (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Lin.plus _ _ _ _ _ q151 _ q1038) 0 q374 q1035 :) :);
                                                   have q1043 := (fun (q1031 : Tropic.Good q8 true true (b w)) => have q1041 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q1031 :);
                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1040) (Tropic.Step.cmp_link _ _ _ _ q1024 q1014) q1041 :) :); have q1045 := (fun (q1026 : ¬Tropic.Cmp q8 q30 (b w) q14) =>
                                                   have q1028 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1026 :); have q1029 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) q1027 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q1028 :); have q1030 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ _ _
                                                   (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl)
                                                   (@Tropic.Op.subRow q8 _ q13))) _ q1029 :); (Tropic.Lin.finish q8 q22 true (b w) true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) q1030 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1043 :) :);
                                                   have q1046 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1040) (Tropic.Step.cmp_link _ _ _ _ q1024 q1014) :); have q1047 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q1045) q1046 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q1053 := (fun (q1048 : ¬Tropic.Cmp q8 q30 q14 q12) => have q1049 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1048 :);
                                                   have q1050 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q1049 (Tropic.Pack.spot (Nat.pow 33 4)) q1036 :); have q1051 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q8 q22 _ q14 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q27)) _ q1050 :); (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q1051 _ q171) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1035 :) :); have q1054 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) (Classical.byContradiction q1053) (Tropic.Step.cmp_link _ _ _ _ q1024 q1014)
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1056 := (fun (q1025 : ¬Tropic.Cmp q8 (Scale.v g) (b w) q12) => have q1055 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q1025 q33 _ (Tropic.Mag.plus _ _ _ _ q1047 _ q1054) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q1055 :) :); have q1057 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w)) (Classical.byContradiction q1056) :); have q1058 := (@Iff.mp _ (¬Tropic.Cmp q8
                                                   (Scale.v g) q12 q14) (@Iff.refl _) q1057 :); have q1059 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1058 (Tropic.Step.cmp_link _ _ _ _ q1024 q1014) _ (@Tropic.Mag.plus q8 q22 _ _ q1018 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1024 q1014 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q1059 :) :); have q1061 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1060 :); have q1066 := (fun
                                                   (q1010 : ¬Tropic.Cmp q8 q30 q16 q17) => have q1062 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) q1010 :); have q1063 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) q1062 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q186 :); have q1064 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) q1061 _ q1063 :); (Tropic.Lin.finish q8 q22 false q16 true (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15))
                                                   (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q1023 _ q1064) 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q1014 :) :); have q1067 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1066) q1014 :); have q1068 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1009 q1067 _ (@Tropic.Mag.plus q8 q22 _ _ q1018 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q17 _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) (Classical.byContradiction q1066) q1014 (Tropic.Mag.twoMark q8 (Scale.v g))))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1068 :) :); have q1070 := (@Iff.mp (q92 = q93) (Tropic.Good q8 false false q16) (@Tropic.Op.eqSub q8 _ q12)
                                                   (Classical.byContradiction q1069) :); have q1071 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Step.of_zero _ _ false q1070) :);
                                                   have q1072 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q983 (Tropic.Pack.spot (Nat.pow 33 11)) q1071 :); have q1073 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.ofZero _ _ true q15 _ q89) _ q1072 :); have q1079 := (fun (q1077 : Tropic.Good q8 true false q15) => have q1078 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q955)
                                                   (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q3) (Tropic.Step.of_zero q8 q13 false q981)) (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q4) q1077) (@Iff.mpr _ _ (@RTrop.eq g q5 1)
                                                   (Classical.byContradiction q1069)))) :); (q1 q1078 :) :); have q1081 := (fun (q982 : ¬Tropic.Promo q8 false q15 q10) => have q1074 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q982 :); have q1075 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) q1074 (Tropic.Pack.spot (Nat.pow 33 5)) q199 :);
                                                   have q1076 := (Tropic.Lin.plus _ _ _ _ _ q1073 _ (Tropic.Lin.plus _ _ _ _ _ q1075 _ q202) :); (Tropic.Lin.finish q8 q22 true q15 false (Tropic.Pack.spot (Nat.pow 33 13))
                                                   (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1))
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12))
                                                   (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11))
                                                   (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q1076 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1079 :) :);
                                                   have q1082 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1081) :); have q1084 := (@Iff.mpr _ (Tropic.Good q8 true false q13) (@RTrop.le g 0 q3)
                                                   (Tropic.Step.of_zero q8 q13 false q981) :); have q1086 := (Iff.mpr (@RTrop.eq g q5 1) (Classical.byContradiction q1069) :); have q1088 := (fun (q1083 : Tropic.Good q8 false false q15) =>
                                                   have q1085 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) (Tropic.Step.of_zero q8 q15 false q1083) :); have q1087 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q955)
                                                   (And.intro q1084 (And.intro q1085 q1086)) :); (q1 q1087 :) :); have q1094 := (fun (q1090 : q18 = q15) => have q1091 := (Tropic.Step.of_zero q8 q15 false (@Iff.mp _ _
                                                   (@Tropic.Op.eqZero q8 q15) q1090) :); have q1092 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) q1091 :); have q1093 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q955)
                                                   (And.intro q1084 (And.intro q1092 q1086)) :); (q1 q1093 :) :); have q1095 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q4) (Iff.mpr (Iff.refl (¬q18 = q15)) q1094) :); have q1097 := (fun
                                                   (q1089 : ¬Tropic.Cmp q8 (Scale.v g) q12 q19) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q19) (@Iff.refl _) q1095 (@Iff.mpr _ _ (@Iff.refl _) q1089) :); have q1098 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) (Classical.byContradiction q1097) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :);
                                                   have q1099 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1082 q1088 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q1101 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1097) q33 :); have q1105 := (fun (q1100 : ¬Tropic.Cmp q8 q30 q19 q15) =>
                                                   have q1102 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q1100 :); have q1103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 17))) q232 (Tropic.Pack.spot (Nat.pow 33 13)) q1102 :); (Tropic.Lin.finish q8 q22 false q19 true (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Lin.plus _ _ _ _ _ q230 _ q1103) 0 q440 q1101 :) :);
                                                   have q1106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Classical.byContradiction q1105) q1101
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1107 := (Tropic.Mag.plus _ _ _ _ q1098 _ (Tropic.Mag.plus _ _ _ _ q1099 _ q1106) :); have q1108 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ q30 _ _ q1082 q1088) _ q1107
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1108 :) :); have q1296 := (fun (q1166 : q18 = q13) => have q1168 := (Tropic.Step.of_zero q8 q13 true (@Iff.mp _ _
                                                   (@Tropic.Op.eqZero q8 q13) q1166) :); have q1169 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q1168 :); have q1174 := (Tropic.Step.of_zero q8 q13 false
                                                   (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q13) q1166) :); have q1175 := (Tropic.Lin.ofGood _ _ _ (c w) _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q1174 :);
                                                   have q1178 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q1168 :); have q1179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) q1178 (Tropic.Pack.spot (Nat.pow 33 5)) q104 :); have q1180 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q14 _ (@Tropic.Lin.radd q8 q22 q14 _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q1179 :);
                                                   have q1182 := (fun (q1177 : ¬Tropic.Good q8 true false q14) => Tropic.Lin.finish q8 q22 true q14 false (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 5)))) q1180 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1177 :);
                                                   have q1183 := (Tropic.Lin.ofGood _ _ _ (c w) _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q1182) :); have q1184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) q1183 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (@Tropic.Lin.ofGood q8 q22 _ _ _ _ _ (@Tropic.spot_intro q8 q22 9 _ 33 rfl rfl)
                                                   (Tropic.Step.of_zero _ _ true q43)) :); have q1185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q101 _ q1184 :); have q1194 := (fun (q1171 : ¬Tropic.Cmp q8 (Scale.v g)
                                                   (c w) q12) => have q1189 := (fun (q1187 : Tropic.Good q8 true true (c w)) => Tropic.Step.cmp_z _ _ _ _ q1171 (Tropic.Step.sign_zero q8 (c w) q40 q1187) :); have q1191 := (fun
                                                   (q1172 : ¬Tropic.Cmp q8 q30 (c w) q12) => have q1173 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1172 :); have q1176 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q1173 (Tropic.Pack.spot (Nat.pow 33 4)) q1175 :); have q1186 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.plus _ _ _ _ _ q97 _ q1176) _ q1185 :); (Tropic.Lin.finish q8 q22 true (c w) true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                   (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 4))))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q1186 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q1189 :) :); have q1192 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl)
                                                   (Classical.byContradiction q1191) (Tropic.Step.cmp_z _ _ _ _ q1171) (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1193 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 (c w) 33 rfl rfl) q1171 q33 _ q1192 (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q1193 :) :); have q1195 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (c w)) (Classical.byContradiction q1194) :); have q1196 := (@Iff.mp _ (¬Tropic.Cmp q8
                                                   (Scale.v g) q12 q17) (@Iff.refl _) q1195 :); have q1214 := (Tropic.Lin.ofGood _ _ _ (b w) _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q1168 :);
                                                   have q1223 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q1174 :); have q1256 := (fun (q1170 : ¬q92 = q93) => have q1201 := (fun
                                                   (q1199 : Tropic.Good q8 false false q16) => q1170 (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 _ q12) q1199) :); have q1204 := (fun (q1202 : ¬Tropic.Cmp q8 (Scale.v g) q12 q16) => @Iff.mp _ (¬¬Grow
                                                   (Scale.v g) 1 q133) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap g q5 _) (@Iff.mpr _ _ (@Iff.refl _) q1170)) (@Iff.mpr _ _ (@Iff.refl _) q1202) :);
                                                   have q1205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Classical.byContradiction q1204) q33
                                                   (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q1208 := (fun (q1198 : Tropic.Cmp q8 q30 q16 q10) => have q1206 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1198 q1201 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q1207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q1198 q1201) _
                                                   (Tropic.Mag.plus _ _ _ _ q1205 _ q1206) (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1207 :) :); have q1209 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1208 :); have q1210 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q127) (Tropic.Pack.spot (Nat.pow 33 0)) q1209 :);
                                                   have q1247 := (fun (q1211 : Tropic.Cmp q8 q30 q16 q14) => have q1222 := (fun (q1220 : Tropic.Good q8 true true q14) => have q1221 := (Tropic.Step.sign_zero _ _
                                                   (Classical.byContradiction q1182) q1220 :); (Tropic.Step.cmp_link _ _ _ _ q1211 q1201 q1221 :) :); have q1227 := (fun (q1219 : ¬Tropic.Cmp q8 q30 q14 (b w)) =>
                                                   have q1224 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q1219 :); have q1225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 4)) q1223
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) q1224 :); (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Lin.plus _ _ _ _ _ q151 _ q1225) 0 q374 q1222 :) :);
                                                   have q1230 := (fun (q1218 : Tropic.Good q8 true true (b w)) => have q1228 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q1218 :);
                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1227) (Tropic.Step.cmp_link _ _ _ _ q1211 q1201) q1228 :) :); have q1232 := (fun (q1213 : ¬Tropic.Cmp q8 q30 (b w) q14) =>
                                                   have q1215 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1213 :); have q1216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) q1214 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q1215 :); have q1217 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ _ _
                                                   (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl)
                                                   (@Tropic.Op.subRow q8 _ q13))) _ q1216 :); (Tropic.Lin.finish q8 q22 true (b w) true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) q1217 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1230 :) :);
                                                   have q1233 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1227) (Tropic.Step.cmp_link _ _ _ _ q1211 q1201) :); have q1234 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q1232) q1233 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q1240 := (fun (q1235 : ¬Tropic.Cmp q8 q30 q14 q12) => have q1236 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1235 :);
                                                   have q1237 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q1236 (Tropic.Pack.spot (Nat.pow 33 4)) q1223 :); have q1238 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q8 q22 _ q14 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q27)) _ q1237 :); (Tropic.Lin.finish q8 q22 true q14 true (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q1238 _ q171) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1222 :) :); have q1241 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) (Classical.byContradiction q1240) (Tropic.Step.cmp_link _ _ _ _ q1211 q1201)
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1243 := (fun (q1212 : ¬Tropic.Cmp q8 (Scale.v g) (b w) q12) => have q1242 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q1212 q33 _ (Tropic.Mag.plus _ _ _ _ q1234 _ q1241) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q1242 :) :); have q1244 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w)) (Classical.byContradiction q1243) :); have q1245 := (@Iff.mp _ (¬Tropic.Cmp q8
                                                   (Scale.v g) q12 q14) (@Iff.refl _) q1244 :); have q1246 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1245 (Tropic.Step.cmp_link _ _ _ _ q1211 q1201) _ (@Tropic.Mag.plus q8 q22 _ _ q1205 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1211 q1201 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q1246 :) :); have q1248 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1247 :); have q1253 := (fun
                                                   (q1197 : ¬Tropic.Cmp q8 q30 q16 q17) => have q1249 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) q1197 :); have q1250 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) q1249 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q186 :); have q1251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) q1248 _ q1250 :); (Tropic.Lin.finish q8 q22 false q16 true (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15))
                                                   (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q1210 _ q1251) 0
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) q1201 :) :); have q1254 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1253) q1201 :); have q1255 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1196 q1254 _ (@Tropic.Mag.plus q8 q22 _ _ q1205 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q17 _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) (Classical.byContradiction q1253) q1201 (Tropic.Mag.twoMark q8 (Scale.v g))))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1255 :) :); have q1257 := (@Iff.mp (q92 = q93) (Tropic.Good q8 false false q16) (@Tropic.Op.eqSub q8 _ q12)
                                                   (Classical.byContradiction q1256) :); have q1258 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Step.of_zero _ _ false q1257) :);
                                                   have q1259 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q1169 (Tropic.Pack.spot (Nat.pow 33 11)) q1258 :); have q1260 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.ofZero _ _ true q15 _ q89) _ q1259 :); have q1266 := (fun (q1264 : Tropic.Good q8 true false q15) => have q1265 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q955)
                                                   (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q3) q1174) (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q4) q1264) (@Iff.mpr _ _ (@RTrop.eq g q5 1) (Classical.byContradiction q1256)))) :);
                                                   (q1 q1265 :) :); have q1268 := (fun (q1167 : ¬Tropic.Promo q8 false q15 q10) => have q1261 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1167 :);
                                                   have q1262 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 0)) q1261 (Tropic.Pack.spot (Nat.pow 33 5)) q199 :); have q1263 := (Tropic.Lin.plus _ _ _ _ _ q1260 _
                                                   (Tropic.Lin.plus _ _ _ _ _ q1262 _ q202) :); (Tropic.Lin.finish q8 q22 true q15 false (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot
                                                   (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                   (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot (Nat.pow 33 11))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 9)))))) q1263 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1266 :) :); have q1269 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1268) :);
                                                   have q1271 := (@Iff.mpr _ (Tropic.Good q8 true false q13) (@RTrop.le g 0 q3) q1174 :); have q1273 := (Iff.mpr (@RTrop.eq g q5 1) (Classical.byContradiction q1256) :); have q1275 := (fun
                                                   (q1270 : Tropic.Good q8 false false q15) => have q1272 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) (Tropic.Step.of_zero q8 q15 false q1270) :);
                                                   have q1274 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q955) (And.intro q1271 (And.intro q1272 q1273)) :); (q1 q1274 :) :); have q1281 := (fun (q1277 : q18 = q15) =>
                                                   have q1278 := (Tropic.Step.of_zero q8 q15 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q15) q1277) :); have q1279 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) q1278 :);
                                                   have q1280 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q955) (And.intro q1271 (And.intro q1279 q1273)) :); (q1 q1280 :) :); have q1282 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q4)
                                                   (Iff.mpr (Iff.refl (¬q18 = q15)) q1281) :); have q1284 := (fun (q1276 : ¬Tropic.Cmp q8 (Scale.v g) q12 q19) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q19) (@Iff.refl _) q1282 (@Iff.mpr _ _
                                                   (@Iff.refl _) q1276) :); have q1285 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl)
                                                   (Classical.byContradiction q1284) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q1286 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1269 q1275 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1288 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1284) q33 :);
                                                   have q1292 := (fun (q1287 : ¬Tropic.Cmp q8 q30 q19 q15) => have q1289 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q1287 :);
                                                   have q1290 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) q232 (Tropic.Pack.spot (Nat.pow 33 13)) q1289 :); (Tropic.Lin.finish q8 q22 false q19 true
                                                   (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16))
                                                   (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot
                                                   (Nat.pow 33 13)))) (Tropic.Lin.plus _ _ _ _ _ q230 _ q1290) 0 q440 q1288 :) :); have q1293 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Classical.byContradiction q1292) q1288 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1294 := (Tropic.Mag.plus _ _ _ _ q1285 _
                                                   (Tropic.Mag.plus _ _ _ _ q1286 _ q1293) :); have q1295 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53
                                                   (Tropic.Step.cmp_link _ q30 _ _ q1269 q1275) _ q1294 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1295 :) :); have q1297 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q3)
                                                   (Iff.mpr (Iff.refl (¬q18 = q13)) q1296) :); have q1299 := (fun (q1165 : ¬Tropic.Cmp q8 (Scale.v g) q12 q20) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q20) (@Iff.refl _) q1297 (@Iff.mpr _ _
                                                   (@Iff.refl _) q1165) :); have q1300 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 18 q20 33 rfl rfl)
                                                   (Classical.byContradiction q1299) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q1304 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1299) q33 :); have q1308 := (fun
                                                   (q1303 : ¬Tropic.Cmp q8 q30 q20 q13) => have q1305 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q1303 :); have q1306 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) q455 (Tropic.Pack.spot (Nat.pow 33 4)) q1305 :); (Tropic.Lin.finish q8 q22 false q20 true (Tropic.Pack.spot (Nat.pow 33 18))
                                                   (Tropic.spot_intro q8 q22 18 q20 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 4))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q454 _ q1306) 0 q873 q1304 :) :); have q1309 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 18 q20 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Classical.byContradiction q1308) q1304 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1357 := (fun (q978 : Tropic.Cmp q8 q30 q13 (b w)) =>
                                                   have q1124 := (fun (q1122 : Tropic.Good q8 true true (b w)) => have q1123 := (Tropic.Step.sign_zero q8 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q1122 :);
                                                   (Tropic.Step.cmp_link _ _ _ _ q978 q1109 q1123 :) :); have q1126 := (fun (q979 : ¬Tropic.Cmp q8 (Scale.v g) (b w) q12) => have q1112 := (fun (q980 : Tropic.Cmp q8 q30 (b w) q12) =>
                                                   have q1110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q980 (Tropic.Step.cmp_link _ _ _ _ q978 q1109)
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5
                                                   (b w) 33 rfl rfl) q979 q33 _ q1110 (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1111 :) :); have q1113 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1112 :); have q1114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q1113 (Tropic.Pack.spot
                                                   (Nat.pow 33 1)) q961 :); have q1118 := (fun (q1115 : Tropic.Promo q8 false (b w) q10) => have q1116 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1115)
                                                   (Tropic.Step.cmp_link _ _ _ _ q978 q1109) :); have q1117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 q1116 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.strong q8 q22 _ _ q12 _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q979 q33) _ (@Tropic.Mag.weak q8 q22 _ q30 _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q10 _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q1115) (Tropic.Step.cmp_link _ _ _ _ q978 q1109) (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q1117 :) :); have q1119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1118 :); have q1120 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 0)) q1119 _ q70 :); have q1121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q1114) _ q1120 :); (Tropic.Lin.finish q8 q22 true (b w) true
                                                   (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) q1121 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1124 :) :); have q1127 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (b w))
                                                   (Classical.byContradiction q1126) :); have q1128 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q12 q14) (@Iff.refl _) q1127 :); have q1156 := (fun (q1130 : ¬q92 = q93) => have q1135 := (fun
                                                   (q1133 : Tropic.Good q8 false false q16) => q1130 (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 _ q12) q1133) :); have q1138 := (fun (q1136 : ¬Tropic.Cmp q8 (Scale.v g) q12 q16) => @Iff.mp _ (¬¬Grow
                                                   (Scale.v g) 1 q133) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap g q5 _) (@Iff.mpr _ _ (@Iff.refl _) q1130)) (@Iff.mpr _ _ (@Iff.refl _) q1136) :);
                                                   have q1139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Classical.byContradiction q1138) q33
                                                   (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q1142 := (fun (q1132 : Tropic.Cmp q8 q30 q16 q10) => have q1140 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1132 q1135 (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q1141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q1132 q1135) _
                                                   (Tropic.Mag.plus _ _ _ _ q1139 _ q1140) (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1141 :) :); have q1143 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1142 :); have q1144 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q127) (Tropic.Pack.spot (Nat.pow 33 0)) q1143 :);
                                                   have q1147 := (fun (q1145 : Tropic.Cmp q8 q30 q16 q14) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q8 q22 _ _ q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q12 _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1128 (@Tropic.Step.cmp_link q8 q30 q16 q14 q1145 q1135) _ (@Tropic.Mag.plus q8 q22 _ _ q1139 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _
                                                   (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1145 q1135 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl)) :);
                                                   have q1148 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1147 :); have q1153 := (fun (q1131 : ¬Tropic.Cmp q8 q30 q16 q17) =>
                                                   have q1149 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) q1131 :); have q1150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                   (Nat.pow 33 15)) q1149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q186 :); have q1151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q1148 _ q1150 :);
                                                   (Tropic.Lin.finish q8 q22 false q16 true (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 13)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot
                                                   (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                   (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
                                                   (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))) (Tropic.Lin.plus _ _ _ _ _ q1144 _ q1151) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1135 :) :);
                                                   have q1154 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1153) q1135 :); have q1155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q278 q1154 _ (@Tropic.Mag.plus q8 q22 _ _ q1139 _ (@Tropic.Mag.weak q8 q22 _ q30 q16 _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) q17 _
                                                   (Tropic.spot_intro q8 q22 15 q17 33 rfl rfl) (Classical.byContradiction q1153) q1135 (Tropic.Mag.twoMark q8 (Scale.v g)))) (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q1155 :) :); have q1157 := (@Iff.mp (q92 = q93) (Tropic.Good q8 false false q16) (@Tropic.Op.eqSub q8 _ q12) (Classical.byContradiction q1156) :);
                                                   have q1158 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q22 11 q16 33 rfl rfl) (Tropic.Step.of_zero _ _ false q1157) :); have q1302 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q978 q1109 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1312 := (fun
                                                   (q1163 : Tropic.Cmp q8 q30 (b w) q14) => have q1164 := (Tropic.Step.cmp_link _ _ _ _ q1163 (Tropic.Step.cmp_link _ _ _ _ q978 q1109) :); have q1301 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1163 (Tropic.Step.cmp_link _ _ _ _ q978 q1109) (Tropic.Mag.twoMark q8 (Scale.v g)) :);
                                                   have q1310 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1300 _ q1301) _ (Tropic.Mag.plus _ _ _ _ q1302 _ q1309) :); have q1311 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1128 q1164 _ q1310 (@Tropic.checked q8 q22 _ 33 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q1311 :) :); have q1313 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1312 :); have q1317 := (fun
                                                   (q1161 : ¬Tropic.Good q8 true false q13) => have q1162 := (Tropic.Lin.ofGood _ _ true (b w) true _ _ (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Step.sign_cover _ _ q1161) :);
                                                   have q1314 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q1162 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q1313 :);
                                                   have q1315 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ _ _ (@Tropic.Lin.radd q8 q22 q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13))) _ q1314 :); (Tropic.Lin.finish q8 q22 true (b w) true
                                                   (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                   (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 3))))) q1315 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1124 :) :); have q1318 := (@Iff.mpr _ (Tropic.Good q8 true false q13) (@RTrop.le g 0 q3)
                                                   (Classical.byContradiction q1317) :); have q1320 := (Iff.mpr (@RTrop.eq g q5 1) (Classical.byContradiction q1156) :); have q1322 := (fun (q1160 : Tropic.Good q8 false false q15) =>
                                                   have q1319 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) (Tropic.Step.of_zero q8 q15 false q1160) :); have q1321 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q955)
                                                   (And.intro q1318 (And.intro q1319 q1320)) :); (q1 q1321 :) :); have q1329 := (fun (q1325 : q18 = q15) => have q1326 := (Tropic.Step.of_zero q8 q15 false (@Iff.mp _ _
                                                   (@Tropic.Op.eqZero q8 q15) q1325) :); have q1327 := (@Iff.mpr _ (Tropic.Good q8 true false q15) (@RTrop.le g 0 q4) q1326 :); have q1328 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q955)
                                                   (And.intro q1318 (And.intro q1327 q1320)) :); (q1 q1328 :) :); have q1330 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q4) (Iff.mpr (Iff.refl (¬q18 = q15)) q1329) :); have q1332 := (fun
                                                   (q1324 : ¬Tropic.Cmp q8 (Scale.v g) q12 q19) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q19) (@Iff.refl _) q1330 (@Iff.mpr _ _ (@Iff.refl _) q1324) :); have q1333 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) (Classical.byContradiction q1332) q33 (Tropic.Mag.rootMark q8 (Scale.v g)) :);
                                                   have q1336 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1332) q33 :); have q1340 := (fun (q1335 : ¬Tropic.Cmp q8 q30 q19 q15) =>
                                                   have q1337 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q1335 :); have q1338 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 17))) q232 (Tropic.Pack.spot (Nat.pow 33 13)) q1337 :); (Tropic.Lin.finish q8 q22 false q19 true (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Lin.plus _ _ _ _ _ q230 _ q1338) 0 q440 q1336 :) :);
                                                   have q1341 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q19 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Classical.byContradiction q1340) q1336
                                                   (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1344 := (fun (q1159 : Tropic.Promo q8 false q15 q10) => have q1323 := (Tropic.Step.cmp_link _ q30 _ _
                                                   (Tropic.Step.promo_cmp _ _ _ _ q1159) q1322 :); have q1334 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl)
                                                   (Tropic.Step.promo_cmp _ _ _ _ q1159) q1322 (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q1342 := (Tropic.Mag.plus _ _ _ _ q1333 _ (Tropic.Mag.plus _ _ _ _ q1334 _ q1341) :);
                                                   have q1343 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q53 q1323 _ q1342
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1343 :) :); have q1345 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q10 33 rfl rfl) q1344 :);
                                                   have q1346 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 11)) q1158 (Tropic.Pack.spot (Nat.pow 33 0)) q1345 :); have q1347 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q8 q22 _ q15 _ (@Tropic.Lin.rzPlus q8 q22 _ q125 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q27))) _ q1346 :); have q1352 := (fun (q1350 : Tropic.Good q8 true false q15) =>
                                                   have q1351 := (And.intro (@Iff.mpr _ _ (@RTrop.le g 0 q2) q955) (@And.intro _ _ q1318 (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le g 0 q4) q1350) q1320)) :); (q1 q1351 :) :); have q1354 := (fun
                                                   (q1129 : ¬Tropic.Promo q8 false q15 q14) => have q1348 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1129 :); have q1349 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 33 3)) q1348 _ q202 :); (Tropic.Lin.finish q8 q22 true q15 false (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
                                                   (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9))
                                                   (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 0))))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q1347 _ q1349) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1352 :) :); have q1355 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1354) :);
                                                   have q1356 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q1128
                                                   (Tropic.Step.cmp_link _ q30 _ _ q1355 q1322) _ (@Tropic.Mag.plus q8 q22 _ _ q1333 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q15 _
                                                   (Tropic.spot_intro q8 q22 13 q15 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q1355 q1322 (Tropic.Mag.twoMark q8 (Scale.v g))) _ q1341))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1356 :) :); have q1358 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q22 5 (b w) 33 rfl rfl) q1357 :);
                                                   have q1362 := (fun (q977 : ¬Tropic.Cmp q8 q30 q13 q14) => have q1359 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) q977 :);
                                                   have q1360 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) q1358 (Tropic.Pack.spot (Nat.pow 33 3)) q1359 :); (Tropic.Lin.finish q8 q22 false q13 true
                                                   (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                   (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.spot
                                                   (Nat.pow 33 3)))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q1360) 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1109 :) :); have q1363 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q1362) q1109 :); have q1364 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q8 q22 10 q12 33 rfl rfl) q976 q1363 _ (@Tropic.Mag.plus q8 q22 _ _ q1300 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q30 q13 _
                                                   (Tropic.spot_intro q8 q22 4 q13 33 rfl rfl) q14 _ (Tropic.spot_intro q8 q22 3 q14 33 rfl rfl) (Classical.byContradiction q1362) q1109 (Tropic.Mag.twoMark q8 (Scale.v g))) _ q1309))
                                                   (@Tropic.checked q8 q22 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q1364 :) :);
                                                   (Tropic.Lin.finish q8 q22 true q9 false (Tropic.Pack.spot (Nat.pow 33 1)) (@Tropic.spot_intro _ _ 1 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 33 0))))) q954 0 (@Tropic.checked q8 q22 _ 33 rfl rfl) q1365 :)
                                                 exact Classical.byContradiction q1367)

theorem avg_const (x : ℝˢ) : w.avg (fun _ => x) = x := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
   let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (a w) 1 Cash.Proof.eps)
   let q6 := Cash.Proof.pre (b w) 1 Cash.Proof.eps
   have q7 := @Cash.Proof.ajs (Obj.El q2) q4 q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
   have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (b w)) q7
   let q9 := Cash.Proof.pre (c w) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.aj (Obj.El q2) q4 q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q11 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.node q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9))
   have q12 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom (Obj.El q2) q4 (c w)) (Cash.Proof.left1 _ _ _ _ _ q10 q11)
   have q13 := @Cash.Proof.cLeaf (Obj.El q2) q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre (a w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := @Cash.Proof.cLeaf (Obj.El q2) q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q17 := Cash.Proof.both _ _ _ _ _ _ _ q13 q16 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q4) (Cash.Proof.normNeg _ _ _ q12 q17) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q19 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 (And.right (And.right (And.right (spec w))))
   let q20 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 q20) rfl
   have q22 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q6)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q22 rfl
   have q24 := Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@Cash.Proof.ajs _ _ _ _)
   have q25 := Cash.Proof.preL (a w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q20)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q25 rfl
   have q27 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q9)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
   have q29 := Cash.Proof.mulL _ _ _ _ _ _ q26 q28 (@Cash.Proof.ajs _ _ _ _)
   have q30 := Cash.Proof.mulL _ _ _ _ _ _ q24 q29 (@Cash.Proof.aj _ _ _ _)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a w)) (@Cash.Proof.normAtom (Obj.El q2) q4 x) q32
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (b w)) (@Cash.Proof.normAtom (Obj.El q2) q4 x) q34
   let q36 := Cash.Proof.pre (a w) 1 q20
   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   let q38 := Cash.Proof.pre x 1 q6
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   have q40 := Cash.Proof.normAdd _ _ _ _ _ q33 q35 (@Cash.Proof.ajs (Obj.El q2) q4 q37 q39)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (c w)) (@Cash.Proof.normAtom (Obj.El q2) q4 x) q41
   let q43 := Cash.Proof.pre x 1 q9
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   let q45 := Cash.Proof.node q44 q37
   have q46 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q4 q37 q44) (@Cash.Proof.aj (Obj.El q2) q4 q39 q45)
   have q47 := @Cash.Proof.cLeaf (Obj.El q2) q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := @Cash.Proof.cLeaf (Obj.El q2) q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := @Cash.Proof.cLeaf (Obj.El q2) q4 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q47 q50 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q52 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q40 q42 q46) q51
   have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 x) q52 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q54 := fun (q31 : Cash.Proof.cmp Cash.Proof.Kind.gt (avg w fun x_1 => x) x) => Cash.Proof.certify _ _ _ _ q53 q31
   have q56 := @Cash.Proof.cLeaf (Obj.El q2) q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 x) q56
   have q58 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q40 q42 q46) q57 (@Cash.Proof.left0 _ _ q39 q45 _ _ _ (@Cash.Proof.aj _ _ q39 _) (@Cash.Proof.aj _ _ _ q45))
   have q59 := fun (q55 : Cash.Proof.cmp Cash.Proof.Kind.gt x (avg w fun x_1 => x)) => Cash.Proof.certify _ _ _ _ q58 q55
   let q61 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
   let q62 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q38) rfl
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q20) rfl
   have q65 := @Cash.Proof.aj (Obj.El q2) q4 q39 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q43) rfl
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q36) rfl
   have q68 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj (Obj.El q2) q4 q44 q37)
   have q69 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node q39 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)) q45
   have q70 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q63 q64 q65) q68 q69
   have q71 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q19 q30) q70
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q38) rfl
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q20) rfl
   have q74 := Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj _ _ _ _)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q43) rfl
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q36) rfl
   have q77 := Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@Cash.Proof.aj _ _ _ _)
   have q78 := Cash.Proof.mulL _ _ _ _ _ _ q74 q77 (@Cash.Proof.aj (Obj.El q2) q4 q61 q62)
   have q79 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q71 q78) q70
   have q81 := fun (q60 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q61 q62)) => have q80 := (Cash.Proof.hadd _ _ _ _ _ q60 q79 (@Cash.Proof.both _ _ q61 q62 _ q45 _ _ _ (@Cash.Proof.both _ _ _ _ q39 _ _ _ _
     (@Cash.Proof.cLeaf _ _ q38 _ _ rfl) q56 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) (@Cash.Proof.both _ _ _ _ q44 q37 _ _ _ (@Cash.Proof.cLeaf _ _ q43 _ _ rfl) (@Cash.Proof.cLeaf _ _ q36 _ _ rfl) (@Cash.Proof.azl
     (Obj.El q2) q4 Cash.Proof.z)) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q80 :)
   have q84 := fun (q1 : ¬(avg w fun x_1 => x) = x) => have q82 := (Or.resolve_left (Or.imp q54 q59 (Cash.Proof.neCases _ _ _ q1)) q81 :); have q83 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q19 q30) q82
     (@Cash.Proof.both _ _ q61 q62 _ q45 _ _ _ (@Cash.Proof.both _ _ _ _ q39 _ _ _ _ (@Cash.Proof.cLeaf _ _ q38 _ _ rfl) q56 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) (@Cash.Proof.both _ _ _ _ q44 q37 _ _ _
     (@Cash.Proof.cLeaf _ _ q43 _ _ rfl) (@Cash.Proof.cLeaf _ _ q36 _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q83 :)
   exact Classical.byContradiction q84)

theorem E_const (x : g.R) : w.E (fun _ => x) = x := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR g
   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   have q4 := @Cash.Proof.normAtom (Scale.R g) q3 (Scale.res g (c w))
   let q5 := Scale.res g (a w)
   have q6 := @Cash.Proof.normAtom (Scale.R g) q3 (Scale.res g (b w))
   have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 q5) q6 (@Cash.Proof.ajs _ _ _ _)
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps)
   let q9 := Cash.Proof.pre (Scale.res g (c w)) 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q11 := Cash.Proof.pre (Scale.res g (b w)) 1 Cash.Proof.eps
   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q13 := @Cash.Proof.aj (Scale.R g) q3 q12 (Cash.Proof.node q8 q10)
   have q14 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q3 q8 q10) q13
   have q15 := @Cash.Proof.cLeaf (Scale.R g) q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := @Cash.Proof.cLeaf (Scale.R g) q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q15 q18 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q20 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q7 q4 q14) q19
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q3) q20 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q22 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 (And.right (And.right (And.right (res_spec w g))))
   let q23 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q3 q23) rfl
   have q25 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q11)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q25 rfl
   let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q28 := Cash.Proof.pre x 1 q11
   let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   have q30 := Cash.Proof.mulL _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs (Scale.R g) q3 q27 q29)
   have q31 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q23)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 rfl
   have q33 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q9)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 rfl
   let q35 := Cash.Proof.pre q5 1 q23
   let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   let q37 := Cash.Proof.pre x 1 q9
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   have q39 := Cash.Proof.mulL _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs (Scale.R g) q3 q36 q38)
   have q40 := Cash.Proof.mulL _ _ _ _ _ _ q30 q39 (@Cash.Proof.aj _ _ _ _)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   have q44 := @Cash.Proof.normMul (Scale.R g) _ q5 x q8 q27 q43 (@Cash.Proof.normAtom (Scale.R g) q3 q5) (@Cash.Proof.normAtom (Scale.R g) q3 x) q42
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   have q47 := @Cash.Proof.normMul (Scale.R g) _ (Scale.res g (b w)) x q12 q27 q46 q6 (@Cash.Proof.normAtom (Scale.R g) q3 x) q45
   have q48 := Cash.Proof.normAdd _ _ _ _ _ q44 q47 (@Cash.Proof.ajs (Scale.R g) q3 q43 q46)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   have q51 := @Cash.Proof.normMul (Scale.R g) _ (Scale.res g (c w)) x q10 q27 q50 q4 (@Cash.Proof.normAtom (Scale.R g) q3 x) q49
   let q52 := Cash.Proof.node q50 q43
   have q53 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q3 q43 q50) (@Cash.Proof.aj (Scale.R g) q3 q46 q52)
   have q54 := @Cash.Proof.cLeaf (Scale.R g) q3 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := @Cash.Proof.cLeaf (Scale.R g) q3 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := @Cash.Proof.cLeaf (Scale.R g) q3 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := @Cash.Proof.both (Scale.R g) _ q50 q43 q38 q36 Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q56 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   let q58 := Cash.Proof.node q38 q36
   have q59 := @Cash.Proof.both (Scale.R g) _ q46 q52 q29 q58 Cash.Proof.z Cash.Proof.z Cash.Proof.z q54 q57 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q60 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q48 q51 q53) q59
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 x) q60 (@Cash.Proof.right0 _ _ q29 q58 q27 _ _ (@Cash.Proof.ajs (Scale.R g) q3 q27 q29) (@Cash.Proof.aj _ _ _ q58))
   have q62 := fun (q41 : Cash.Proof.cmp Cash.Proof.Kind.gt (E w fun x_1 => x) x) => Cash.Proof.certify _ _ _ _ q61 q41
   have q64 := @Cash.Proof.cLeaf (Scale.R g) q3 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 x) q64
   have q66 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q48 q51 q53) q65 (@Cash.Proof.left0 _ _ q46 q52 _ _ _ (@Cash.Proof.aj _ _ q46 _) (@Cash.Proof.aj _ _ _ q52))
   have q67 := fun (q63 : Cash.Proof.cmp Cash.Proof.Kind.gt x (E w fun x_1 => x)) => Cash.Proof.certify _ _ _ _ q66 q63
   let q69 := Cash.Proof.node q29 q27
   let q70 := Cash.Proof.node q69 q58
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q37) (@Eq.refl Bool true)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q35) (@Eq.refl Bool true)
   let q73 : (Scale.R g) := Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps
   have q74 := @Cash.Proof.mulL (Scale.R g) _ q38 q36 q73 q50 q43 q52 q71 q72 (@Cash.Proof.aj (Scale.R g) q3 q50 q43)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q28) (@Eq.refl Bool true)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q23) rfl
   let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   let q78 := Cash.Proof.node q46 q77
   have q79 := @Cash.Proof.mulL (Scale.R g) _ q29 q27 q73 q46 q77 q78 q75 q76 (@Cash.Proof.aj (Scale.R g) q3 q46 q77)
   have q80 := Cash.Proof.mulL _ _ _ _ _ _ q79 q74 (@Cash.Proof.aj (Scale.R g) q3 q78 q52)
   have q81 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q22 q40) q80
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q28) rfl
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q23) rfl
   have q84 := @Cash.Proof.mulL (Scale.R g) _ q46 q77 q73 q29 q27 q69 q82 q83 (@Cash.Proof.aj (Scale.R g) q3 q29 q27)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q37) rfl
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q35) rfl
   have q87 := @Cash.Proof.mulL (Scale.R g) _ q50 q43 q73 q38 q36 q58 q85 q86 (@Cash.Proof.aj (Scale.R g) q3 q38 q36)
   have q88 := @Cash.Proof.mulL (Scale.R g) _ q78 q52 q73 q69 q58 q70 q84 q87 (@Cash.Proof.aj (Scale.R g) q3 q69 q58)
   have q89 := @Cash.Proof.heqMul (Scale.R g) _ (Cash.Proof.node q78 q52) q73 q70 q81 q88
   have q90 := @Cash.Proof.cLeaf (Scale.R g) q3 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q91 := Cash.Proof.both _ _ _ _ _ _ _ q90 q64 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q92 := @Cash.Proof.cLeaf (Scale.R g) q3 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q93 := @Cash.Proof.cLeaf (Scale.R g) q3 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q94 := Cash.Proof.both _ _ _ _ _ _ _ q92 q93 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q95 := Cash.Proof.both _ _ _ _ _ _ _ q91 q94 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q97 := fun (q68 : Cash.Proof.Holds Cash.Proof.Kind.gt q70) => have q96 := (Cash.Proof.hadd _ _ _ _ _ q68 (Cash.Proof.heqMul _ _ _ q89 q80) q95 :); (Cash.Proof.hfalse q96 :)
   have q100 := fun (q1 : ¬(E w fun x_1 => x) = x) => have q98 := (Or.resolve_left (Or.imp q62 q67 (Cash.Proof.neCases _ _ _ q1)) q97 :); have q99 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q22 q40) q98 q95 :);
     (Cash.Proof.hfalse q99 :)
   exact Classical.byContradiction q100)

instance : Summator w.avg where
  Valid _ := True
  valid_const _ := trivial
  valid_add _ _ := trivial
  valid_mul _ {_} _ := trivial
  mass := 1
  map_const _ := by rw [avg_const, one_mul]
  map_add _ _ := by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 _ _
                     let q2 := fixed ℝ
                     let q3 := avg w fun i => qi1 i + qi2 i
                     let q4 := avg w qi1 + avg w qi2
                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q7 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                     have q8 := @Cash.Proof.epsL (Obj.El q2) q7 (Cash.Proof.pre (qi1 Pin.a) 1 Cash.Proof.eps)
                     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a w) _ _ _ 1 q8) rfl
                     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (a w)) (@Cash.Proof.normAtom (Obj.El q2) q7 (qi1 Pin.a)) q9
                     have q11 := @Cash.Proof.epsL (Obj.El q2) q7 (Cash.Proof.pre (qi1 Pin.b) 1 Cash.Proof.eps)
                     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (b w) _ _ _ 1 q11) rfl
                     have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (b w)) (@Cash.Proof.normAtom (Obj.El q2) q7 (qi1 Pin.b)) q12
                     have q14 := Cash.Proof.normAdd _ _ _ _ _ q10 q13 (@Cash.Proof.ajs _ _ _ _)
                     have q15 := @Cash.Proof.epsL (Obj.El q2) q7 (Cash.Proof.pre (qi1 Pin.c) 1 Cash.Proof.eps)
                     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (c w) _ _ _ 1 q15) rfl
                     have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (c w)) (@Cash.Proof.normAtom (Obj.El q2) q7 (qi1 Pin.c)) q16
                     have q18 := Cash.Proof.normAdd _ _ _ _ _ q14 q17 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                     have q19 := @Cash.Proof.epsL (Obj.El q2) q7 (Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps)
                     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a w) _ _ _ 1 q19) rfl
                     have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (a w)) (@Cash.Proof.normAtom (Obj.El q2) q7 (qi2 Pin.a)) q20
                     have q22 := @Cash.Proof.epsL (Obj.El q2) q7 (Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps)
                     have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (b w) _ _ _ 1 q22) rfl
                     have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (b w)) (@Cash.Proof.normAtom (Obj.El q2) q7 (qi2 Pin.b)) q23
                     have q25 := Cash.Proof.normAdd _ _ _ _ _ q21 q24 (@Cash.Proof.ajs _ _ _ _)
                     have q26 := @Cash.Proof.epsL (Obj.El q2) q7 (Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps)
                     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (c w) _ _ _ 1 q26) rfl
                     have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (c w)) (@Cash.Proof.normAtom (Obj.El q2) q7 (qi2 Pin.c)) q27
                     have q29 := Cash.Proof.normAdd _ _ _ _ _ q25 q28 (@Cash.Proof.ajs _ _ _ _)
                     have q30 := Cash.Proof.normAdd _ _ _ _ _ q18 q29 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.right0 _ _ _ _ _ _ _
                       (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                     have q31 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (a w)) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (qi1 Pin.a))
                       (@Cash.Proof.normAtom (Obj.El q2) q7 (qi2 Pin.a)) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ _ _ q20 q9 (@Cash.Proof.ajs _ _ _ _))) (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7
                       (b w)) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (qi1 Pin.b)) (@Cash.Proof.normAtom (Obj.El q2) q7 (qi2 Pin.b)) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ _ _ q23 q12
                       (@Cash.Proof.ajs _ _ _ _))) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                     have q32 := Cash.Proof.normAdd _ _ _ _ _ q31 (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (c w)) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (qi1 Pin.c))
                       (@Cash.Proof.normAtom (Obj.El q2) q7 (qi2 Pin.c)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ _ _ q16 q27 (@Cash.Proof.ajs _ _ _ _))) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _)
                       (@Cash.Proof.aj _ _ _ _))
                     have q33 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre (b w) 1 (Cash.Proof.pre (qi1 Pin.b) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q34 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre (c w) 1 (Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q35 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre (c w) 1 (Cash.Proof.pre (qi1 Pin.c) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                     have q37 := Cash.Proof.both _ _ _ _ _ _ _ q36 q33 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                     have q38 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre (a w) 1 (Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q39 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre (b w) 1 (Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q40 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre (a w) 1 (Cash.Proof.pre (qi1 Pin.a) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                     have q42 := Cash.Proof.both _ _ _ _ _ _ _ q41 q38 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                     have q43 := Cash.Proof.both _ _ _ _ _ _ _ q37 q42 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                     have q44 := Cash.Proof.normSub (avg w qi1 + (a w * qi2 Pin.a + b w * qi2 Pin.b + c w * qi2 Pin.c)) _ _ _ _ q30 (Cash.Proof.normNeg _ _ _ q32 q43) q43
                     have q45 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q44 q5
                     have q48 := fun (q46 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q32 (@Cash.Proof.normNeg _ _ _ _ _ q30 q43) q43) q46
                     have q50 := @Cash.Proof.mzl (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                     have q51 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Obj.El q2) q7) q50
                     have q53 := fun (q49 : Cash.Proof.Holds (K := Obj.El q2) Cash.Proof.Kind.gt Cash.Proof.z) => have q52 := (Cash.Proof.hadd _ _ _ _ _ q49 q51 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q52 :)
                     have q56 := fun (q1 : ¬q3 = q4) => have q54 := (Or.resolve_left (Or.imp q45 q48 (Cash.Proof.neCases _ _ _ q1)) q53 :); have q55 := (Cash.Proof.hadd _ _ _ _ _ q54 (@Cash.Proof.hz (Obj.El q2) q7) (@Cash.Proof.azl
                       (Obj.El q2) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q55 :)
                     exact Classical.byContradiction q56)
  map_mul _ {_} _ := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 _
                         let q2 := fixed ℝ
                         let q3 := avg w fun i => qi1 * qi2 i
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
                         have q7 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps)
                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a w) _ _ _ 1 q7) rfl
                         have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (a w)) (@Cash.Proof.normAtom (Obj.El q2) q6 (qi2 Pin.a)) q8
                         have q10 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps)
                         have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (b w) _ _ _ 1 q10) rfl
                         have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (b w)) (@Cash.Proof.normAtom (Obj.El q2) q6 (qi2 Pin.b)) q11
                         have q13 := Cash.Proof.normAdd _ _ _ _ _ q9 q12 (@Cash.Proof.ajs _ _ _ _)
                         have q14 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps)
                         have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (c w) _ _ _ 1 q14) rfl
                         have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (c w)) (@Cash.Proof.normAtom (Obj.El q2) q6 (qi2 Pin.c)) q15
                         have q17 := Cash.Proof.normAdd _ _ _ _ _ q13 q16 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                         have q18 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre (c w) 1 (Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps))
                         have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q18) rfl
                         have q20 := Cash.Proof.preR (a w) _ _ _ 1 (Cash.Proof.preL qi1 _ _ _ 1 q7)
                         have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                         let q22 := Cash.Proof.pre qi1 1 (Cash.Proof.pre (c w) 1 (Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps))
                         let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                         let q24 := Cash.Proof.pre (a w) 1 (Cash.Proof.pre qi1 1 (Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps))
                         let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                         have q26 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.ajs (Obj.El q2) q6 q23 q25)
                         have q27 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre (b w) 1 (Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps))
                         have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q27) rfl
                         let q29 := Cash.Proof.pre qi1 1 (Cash.Proof.pre (b w) 1 (Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps))
                         have q30 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.node q25 q23)
                         have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 qi1) q17 (Cash.Proof.mulR _ _ _ _ _ _ q28 q26 q30)
                         have q32 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre qi1 1 (Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps))
                         have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a w) _ _ _ 1 q32) rfl
                         have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q7) rfl
                         have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 qi1) (@Cash.Proof.normAtom (Obj.El q2) q6 (qi2 Pin.a)) q34
                         have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (a w)) q35 q33
                         have q37 := Cash.Proof.preR qi1 _ _ _ 1 (Cash.Proof.preL (b w) _ _ _ 1 q10)
                         have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                         have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q10) rfl
                         have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 qi1) (@Cash.Proof.normAtom (Obj.El q2) q6 (qi2 Pin.b)) q39
                         have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (b w)) q40 q38
                         have q42 := Cash.Proof.normAdd _ _ _ _ _ q36 q41 (@Cash.Proof.ajs _ _ q25 _)
                         have q43 := Cash.Proof.preR qi1 _ _ _ 1 (Cash.Proof.preL (c w) _ _ _ 1 q14)
                         have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                         have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q14) rfl
                         have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 qi1) (@Cash.Proof.normAtom (Obj.El q2) q6 (qi2 Pin.c)) q45
                         have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (c w)) q46 q44
                         have q48 := Cash.Proof.normAdd _ _ _ _ _ q42 q47 (@Cash.Proof.left1 _ _ _ q25 q23 _ _ (@Cash.Proof.aj _ _ q25 q23) q30)
                         have q49 := @Cash.Proof.cLeaf (Obj.El q2) q6 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q50 := @Cash.Proof.cLeaf (Obj.El q2) q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q51 := @Cash.Proof.cLeaf (Obj.El q2) q6 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q52 := @Cash.Proof.both (Obj.El q2) _ q25 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) Cash.Proof.z Cash.Proof.z Cash.Proof.z q50 q51 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                         have q53 := Cash.Proof.both _ _ _ _ _ _ _ q49 q52 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                         have q54 := Cash.Proof.normSub _ _ _ _ _ q31 (Cash.Proof.normNeg _ _ _ q48 q53) q53
                         have q55 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (qi1 * avg w qi2)) => Cash.Proof.certify _ _ _ _ q54 q4
                         have q58 := fun (q56 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 * avg w qi2) q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q48 (@Cash.Proof.normNeg _ _ _ _ _ q31 q53) q53) q56
                         have q60 := @Cash.Proof.mzl (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                         have q61 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Obj.El q2) q6) q60
                         have q63 := fun (q59 : Cash.Proof.Holds (K := Obj.El q2) Cash.Proof.Kind.gt Cash.Proof.z) => have q62 := (Cash.Proof.hadd _ _ _ _ _ q59 q61 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q62 :)
                         have q66 := fun (q1 : ¬q3 = qi1 * avg w qi2) => have q64 := (Or.resolve_left (Or.imp q55 q58 (Cash.Proof.neCases _ _ _ q1)) q63 :); have q65 := (Cash.Proof.hadd _ _ _ _ _ q64 (@Cash.Proof.hz (Obj.El q2) q6)
                           (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q65 :)
                         exact Classical.byContradiction q66)

instance : Ascend w.avg (· ≤ ·) where
  lift _ {_ _} _ _ h := by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2 _ _
                            let q2 := fixed ℝ
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
                            let q5 := Cash.Proof.pre (qi1 Pin.b) 1 Cash.Proof.eps
                            have q6 := @Cash.Proof.cLeaf (Obj.El q2) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.b)) q6
                            let q8 := Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps
                            have q9 := @Cash.Proof.ajs (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                            have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.b)) q7 q9
                            have q11 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q10 (h Pin.b)
                            have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q4) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q13 := @Cash.Proof.azr (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b w) 1 Cash.Proof.eps))
                            have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (b w)) q12 q13
                            have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (And.left (And.right (spec w)))
                            have q16 := Cash.Proof.preR (b w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q5)
                            have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q16 rfl
                            have q18 := Cash.Proof.preR (b w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q8)
                            have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                            have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.aj _ _ _ _)
                            let q21 := Cash.Proof.pre (qi1 Pin.a) 1 Cash.Proof.eps
                            have q22 := Cash.Proof.preL (a w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q21)
                            have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                            have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.a)) q23
                            have q25 := Cash.Proof.preL (b w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q5)
                            have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                            have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (b w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.b)) q26
                            have q28 := Cash.Proof.normAdd _ _ _ _ _ q24 q27 (@Cash.Proof.aj _ _ _ _)
                            let q29 := Cash.Proof.pre (qi1 Pin.c) 1 Cash.Proof.eps
                            have q30 := Cash.Proof.preL (c w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q29)
                            have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                            have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (c w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.c)) q31
                            have q33 := Cash.Proof.normAdd _ _ _ _ _ q28 q32 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            let q34 := Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps
                            have q35 := Cash.Proof.preL (a w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q34)
                            have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                            have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.a)) q36
                            have q38 := Cash.Proof.preL (b w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q8)
                            have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                            have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (b w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.b)) q39
                            have q41 := Cash.Proof.normAdd _ _ _ _ _ q37 q40 (@Cash.Proof.aj _ _ _ _)
                            let q42 := Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps
                            have q43 := Cash.Proof.preL (c w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q42)
                            have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                            have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (c w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.c)) q44
                            have q46 := Cash.Proof.normAdd _ _ _ _ _ q41 q45 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            have q47 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre (b w) 1 q8) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q48 := Cash.Proof.pre (c w) 1 q42
                            have q49 := @Cash.Proof.cLeaf (Obj.El q2) q4 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q50 := Cash.Proof.pre (a w) 1 q34
                            have q51 := @Cash.Proof.cLeaf (Obj.El q2) q4 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q52 := Cash.Proof.both _ _ _ _ _ _ _ q49 q51 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q53 := Cash.Proof.both _ _ _ _ _ _ _ q52 q47 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b w) 1 q5)
                            let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                            let q56 := Cash.Proof.node q54 q55
                            let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                            have q58 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q4 q54 q55) (@Cash.Proof.aj (Obj.El q2) q4 q56 q57)
                            let q59 := Cash.Proof.node q56 q57
                            let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (b w) 1 q8)
                            have q61 := Cash.Proof.right0 _ _ _ _ _ q58 (@Cash.Proof.aj (Obj.El q2) q4 q59 q60)
                            let q62 := Cash.Proof.pre (c w) 1 q29
                            let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                            let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (a w) 1 q21)
                            have q65 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node q63 q64) (Cash.Proof.node q59 q60)
                            have q66 := Cash.Proof.normSub _ _ _ _ _ q33 (Cash.Proof.normNeg _ _ _ q46 q53) (Cash.Proof.left1 _ _ _ _ _ q61 q65)
                            have q68 := @Cash.Proof.cLeaf (Obj.El q2) q4 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.c)) q68
                            have q70 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q42) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
                            have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.c)) q69 q70
                            have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 (h Pin.c)
                            have q73 := @Cash.Proof.azr (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (c w) 1 Cash.Proof.eps))
                            have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (c w)) q12 q73
                            have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 (And.left (And.right (And.right (spec w))))
                            have q76 := Cash.Proof.preR (c w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q42)
                            have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                            have q78 := Cash.Proof.preR (c w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q29)
                            have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q78 rfl
                            have q80 := Cash.Proof.mulL _ _ _ _ _ _ q77 q79 (@Cash.Proof.ajs _ _ _ _)
                            have q81 := @Cash.Proof.cLeaf (Obj.El q2) q4 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q82 := @Cash.Proof.left1 (Obj.El q2) _ q54 q55 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) Cash.Proof.z q54 q81 (@Cash.Proof.azr (Obj.El q2) q4 q54)
                            have q83 := Cash.Proof.left0 _ _ _ _ _ q82 (@Cash.Proof.aj (Obj.El q2) q4 q54 q57)
                            let q84 := Cash.Proof.node q54 q57
                            have q85 := Cash.Proof.left0 _ _ _ _ _ q83 (@Cash.Proof.aj (Obj.El q2) q4 q84 q60)
                            have q86 := @Cash.Proof.cLeaf (Obj.El q2) q4 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q87 := @Cash.Proof.left0 (Obj.El q2) _ q63 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) Cash.Proof.z q64 q86 (@Cash.Proof.azl (Obj.El q2) q4 q64)
                            have q88 := @Cash.Proof.aj (Obj.El q2) q4 q64 (Cash.Proof.node q84 q60)
                            have q90 := @Cash.Proof.cLeaf (Obj.El q2) q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.a)) q90
                            have q92 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                            have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.a)) q91 q92
                            have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q93 (h Pin.a)
                            have q95 := @Cash.Proof.azr (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (a w) 1 Cash.Proof.eps))
                            have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a w)) q12 q95
                            have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 (And.left (spec w))
                            have q98 := Cash.Proof.preR (a w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q34)
                            have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                            have q100 := Cash.Proof.preR (a w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q21)
                            have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 rfl
                            have q102 := Cash.Proof.mulL _ _ _ _ _ _ q99 q101 (@Cash.Proof.ajs _ _ _ _)
                            have q103 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre (a w) 1 q21) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q104 := @Cash.Proof.cLeaf (Obj.El q2) q4 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q105 := Cash.Proof.left1 _ _ _ _ _ q104 (@Cash.Proof.azr (Obj.El q2) q4 q54)
                            have q106 := Cash.Proof.left0 _ _ _ _ _ q105 (@Cash.Proof.aj (Obj.El q2) q4 q54 q60)
                            have q107 := @Cash.Proof.azl (Obj.El q2) q4 (Cash.Proof.node q54 q60)
                            have q110 := fun (q1 : ¬avg w qi1 ≤ avg w qi2) => have q67 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q66 (Cash.Proof.negLE _ _ _ q1) :); have q89 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q67
                              (Cash.Proof.hmul _ _ _ _ _ q72 q75 q80) (Cash.Proof.both _ _ _ _ _ _ _ q87 q85 q88) :); have q108 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q89 (Cash.Proof.hmul _ _ _ _ _ q94 q97 q102)
                              (Cash.Proof.both _ _ _ _ _ _ _ q103 q106 q107) :); have q109 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q11 q15 q20) q108 (@Cash.Proof.both _ _ _ _ q54 q60 _ _ _
                              (@Cash.Proof.cLeaf _ _ _ _ _ rfl) q47 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q109 :)
                            exact Classical.byContradiction q110)

instance : Ascend w.avg (· < ·) where
  lift _ {_ _} _ _ h := by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2 _ _
                            let q2 := fixed ℝ
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
                            let q5 := Cash.Proof.pre (b w) 1 Cash.Proof.eps
                            have q6 := @Cash.Proof.cLeaf (Obj.El q2) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                            let q9 := Cash.Proof.pre (qi1 Pin.a) 1 Cash.Proof.eps
                            have q10 := Cash.Proof.preL (a w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q9)
                            have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                            have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.a)) q11
                            let q13 := Cash.Proof.pre (qi1 Pin.b) 1 Cash.Proof.eps
                            have q14 := Cash.Proof.preL (b w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q13)
                            have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                            have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (b w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.b)) q15
                            have q17 := Cash.Proof.normAdd _ _ _ _ _ q12 q16 (@Cash.Proof.aj _ _ _ _)
                            let q18 := Cash.Proof.pre (qi1 Pin.c) 1 Cash.Proof.eps
                            have q19 := Cash.Proof.preL (c w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q18)
                            have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                            have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (c w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.c)) q20
                            have q22 := Cash.Proof.normAdd _ _ _ _ _ q17 q21 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            let q23 := Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps
                            have q24 := Cash.Proof.preL (a w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q23)
                            have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                            have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.a)) q25
                            let q27 := Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps
                            have q28 := Cash.Proof.preL (b w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q27)
                            have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                            have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (b w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.b)) q29
                            have q31 := Cash.Proof.normAdd _ _ _ _ _ q26 q30 (@Cash.Proof.aj _ _ _ _)
                            let q32 := Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps
                            have q33 := Cash.Proof.preL (c w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q32)
                            have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                            have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (c w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.c)) q34
                            have q36 := Cash.Proof.normAdd _ _ _ _ _ q31 q35 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            let q37 := Cash.Proof.pre (b w) 1 q27
                            have q38 := @Cash.Proof.cLeaf (Obj.El q2) q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q39 := Cash.Proof.pre (c w) 1 q32
                            have q40 := @Cash.Proof.cLeaf (Obj.El q2) q4 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q41 := Cash.Proof.pre (a w) 1 q23
                            have q42 := @Cash.Proof.cLeaf (Obj.El q2) q4 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q43 := Cash.Proof.both _ _ _ _ _ _ _ q40 q42 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q44 := Cash.Proof.both _ _ _ _ _ _ _ q43 q38 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            let q45 := Cash.Proof.pre (b w) 1 q13
                            let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                            let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                            let q48 := Cash.Proof.node q46 q47
                            let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
                            have q50 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q4 q46 q47) (@Cash.Proof.aj (Obj.El q2) q4 q48 q49)
                            let q51 := Cash.Proof.node q48 q49
                            let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                            have q53 := Cash.Proof.right0 _ _ _ _ _ q50 (@Cash.Proof.aj (Obj.El q2) q4 q51 q52)
                            let q54 := Cash.Proof.pre (c w) 1 q18
                            let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                            let q56 := Cash.Proof.pre (a w) 1 q9
                            let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
                            have q58 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node q55 q57) (Cash.Proof.node q51 q52)
                            have q59 := Cash.Proof.normSub _ _ _ _ _ q22 (Cash.Proof.normNeg _ _ _ q36 q44) (Cash.Proof.left1 _ _ _ _ _ q53 q58)
                            have q61 := @Cash.Proof.cLeaf (Obj.El q2) q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.c)) q61
                            have q63 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                            have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.c)) q62 q63
                            have q65 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q64 (h Pin.c)
                            have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q4) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (c w) 1 Cash.Proof.eps)
                            have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (c w)) q66 (@Cash.Proof.azr (Obj.El q2) q4 q67)
                            have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q68 (And.left (And.right (And.right (spec w))))
                            have q70 := Cash.Proof.preR (c w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q32)
                            have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                            have q72 := Cash.Proof.preR (c w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q18)
                            have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
                            have q74 := Cash.Proof.mulL _ _ _ _ _ _ q71 q73 (@Cash.Proof.ajs _ _ _ _)
                            have q75 := @Cash.Proof.cLeaf (Obj.El q2) q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.a)) q75
                            have q77 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                            have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.a)) q76 q77
                            have q79 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q78 (h Pin.a)
                            let q80 := Cash.Proof.pre (a w) 1 Cash.Proof.eps
                            let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
                            have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a w)) q66 (@Cash.Proof.azr (Obj.El q2) q4 q81)
                            have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q82 (And.left (spec w))
                            have q84 := Cash.Proof.preR (a w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q23)
                            have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                            have q86 := Cash.Proof.preR (a w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q9)
                            have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q86 rfl
                            have q88 := Cash.Proof.mulL _ _ _ _ _ _ q85 q87 (@Cash.Proof.ajs _ _ _ _)
                            have q89 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q65 q69 q74) (Cash.Proof.hmul _ _ _ _ _ q79 q83 q88) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
                              (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            have q90 := @Cash.Proof.cLeaf (Obj.El q2) q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi1 Pin.b)) q90
                            have q92 := @Cash.Proof.ajs (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                            have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (qi2 Pin.b)) q91 q92
                            have q94 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q93 (h Pin.b)
                            have q95 := Cash.Proof.preR (b w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q13)
                            have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q95 rfl
                            have q97 := Cash.Proof.preR (b w) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q27)
                            have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                            have q99 := Cash.Proof.mulL _ _ _ _ _ _ q96 q98 (@Cash.Proof.aj _ _ _ _)
                            let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                            let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                            let q102 := Cash.Proof.node q101 q100
                            let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                            have q104 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q4 q100 q101) (@Cash.Proof.aj (Obj.El q2) q4 q102 q103)
                            let q105 := Cash.Proof.node q102 q103
                            let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                            have q107 := Cash.Proof.right0 _ _ _ _ _ q104 (@Cash.Proof.aj (Obj.El q2) q4 q105 q106)
                            let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                            have q109 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node q108 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)) (Cash.Proof.node q105 q106)
                            have q111 := @Cash.Proof.cLeaf (Obj.El q2) q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q112 := @Cash.Proof.cLeaf (Obj.El q2) q4 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q113 := Cash.Proof.both _ _ _ _ _ _ _ q111 q112 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q114 := @Cash.Proof.cLeaf (Obj.El q2) q4 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q115 := @Cash.Proof.both (Obj.El q2) _ q48 q49 q102 q103 Cash.Proof.z Cash.Proof.z Cash.Proof.z q113 q114 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q116 := @Cash.Proof.cLeaf (Obj.El q2) q4 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q117 := @Cash.Proof.both (Obj.El q2) _ q51 q52 q105 q106 Cash.Proof.z Cash.Proof.z Cash.Proof.z q115 q116 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q118 := @Cash.Proof.cLeaf (Obj.El q2) q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q119 := @Cash.Proof.cLeaf (Obj.El q2) q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q120 := Cash.Proof.both _ _ _ _ _ _ _ q118 q119 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q121 := Cash.Proof.both _ _ _ _ _ _ _ q120 q117 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q125 := @Cash.Proof.cLeaf (Obj.El q2) q4 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q127 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (b w)) q66 (@Cash.Proof.azr (Obj.El q2) q4 q8)
                            have q128 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q127 (And.left (And.right (spec w)))
                            have q133 := Cash.Proof.preL (b w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q32)
                            have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q133 rfl
                            have q135 := Cash.Proof.preL (b w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q18)
                            have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q135 rfl
                            have q137 := Cash.Proof.mulR _ _ _ _ _ _ q134 q136 (@Cash.Proof.aj _ _ _ _)
                            have q139 := @Cash.Proof.epsR (Obj.El q2) q4 (Cash.Proof.pre (b w) 1 q32)
                            have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q139 rfl
                            have q141 := @Cash.Proof.epsR (Obj.El q2) q4 (Cash.Proof.pre (b w) 1 q18)
                            have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q141 rfl
                            have q143 := Cash.Proof.mulL _ _ _ _ _ _ q140 q142 (@Cash.Proof.aj _ _ _ _)
                            have q144 := Cash.Proof.preL (a w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q32)
                            have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 rfl
                            have q146 := Cash.Proof.preL (a w) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q18)
                            have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q146 rfl
                            have q148 := Cash.Proof.mulR _ _ _ _ _ _ q145 q147 (@Cash.Proof.ajs _ _ _ _)
                            let q150 := Cash.Proof.pre (a w) 1 q18
                            have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q150) rfl
                            let q152 := Cash.Proof.pre (a w) 1 q32
                            have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q152) rfl
                            have q154 := Cash.Proof.mulL _ _ _ _ _ _ q151 q153 (@Cash.Proof.aj _ _ _ _)
                            let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q152
                            let q156 := Cash.Proof.node q47 q155
                            have q157 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q4 q47 q155) (@Cash.Proof.aj (Obj.El q2) q4 q46 q156)
                            let q158 := Cash.Proof.node q46 q156
                            have q159 := Cash.Proof.left0 _ _ _ _ _ q157 (@Cash.Proof.aj (Obj.El q2) q4 q158 q49)
                            let q160 := Cash.Proof.node q158 q49
                            have q161 := Cash.Proof.left0 _ _ _ _ _ q159 (@Cash.Proof.aj (Obj.El q2) q4 q160 q52)
                            let q162 := Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                            let q163 := Cash.Proof.node q162 q55
                            have q164 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q4 q55 q162) (@Cash.Proof.aj (Obj.El q2) q4 q163 q57)
                            have q165 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node q163 q57) (Cash.Proof.node q160 q52)
                            have q167 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ q81 q8 _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a w)) (@Cash.Proof.normAtom (Obj.El q2) q4 (b w)) (@Cash.Proof.ajs _ _ q81 q8))
                              (@Cash.Proof.normAtom (Obj.El q2) q4 (c w)) (@Cash.Proof.left1 _ _ q8 q81 q67 _ _ (@Cash.Proof.aj _ _ q81 q67) (@Cash.Proof.aj _ _ q8 _))
                            have q168 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre (c w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q169 := Cash.Proof.both _ _ _ _ _ _ _ q125 q168 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q170 := Cash.Proof.both _ _ _ _ _ _ _ q6 q169 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q171 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q4) (Cash.Proof.normNeg _ _ _ q167 q170) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            have q172 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q171 (And.right (And.right (And.right (spec w))))
                            have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps) rfl
                            have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q5) rfl
                            have q175 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q8
                            have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q80) rfl
                            have q177 := @Cash.Proof.epsR (Obj.El q2) q4 (Cash.Proof.pre (c w) 1 Cash.Proof.eps)
                            have q178 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q177 rfl
                            have q179 := Cash.Proof.mulL _ _ _ _ _ _ q176 q178 (@Cash.Proof.aj (Obj.El q2) q4 q81 q67)
                            have q180 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q8) (Cash.Proof.node q81 q67)
                            have q181 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q173 q174 q175) q179 q180
                            have q182 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.heqMul _ _ _ q172 q181) (@Cash.Proof.right0 _ _ _ _ _ q8 _ (@Cash.Proof.right0 _ _ _ q8 _ _ q8
                              (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ q8)) (@Cash.Proof.aj _ _ q8 _))
                            have q183 := Cash.Proof.mulL _ _ _ _ _ _ q145 q34 (@Cash.Proof.ajs _ _ _ q100)
                            have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 rfl
                            have q185 := Cash.Proof.mulL _ _ _ _ _ _ q147 q184 (@Cash.Proof.aj _ _ _ q108)
                            let q186 := Cash.Proof.leaf ⟨1, 0, 0⟩ q152
                            let q187 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q150) q108
                            have q188 := @Cash.Proof.ajs (Obj.El q2) q4 (Cash.Proof.node q100 q186) q187
                            let q189 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b w) 1 q32)
                            let q190 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (b w) 1 q18)
                            let q191 := Cash.Proof.node q100 q190
                            have q192 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q4 q190 q100) (@Cash.Proof.aj (Obj.El q2) q4 q191 q186)
                            have q193 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node q187 q189) (Cash.Proof.node q191 q186)
                            have q194 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q4 q189 q187) q192 q193
                            have q195 := Cash.Proof.mulL _ _ _ _ _ _ q137 (Cash.Proof.mulR _ _ _ _ _ _ q183 q185 q188) q194
                            have q196 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q182 q65 q195
                            have q197 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q79 q83 q88) q196 (@Cash.Proof.both _ _ _ q103 _ _ _ _ _ (@Cash.Proof.right1 _ _ q187 q189 _ _ _
                              (@Cash.Proof.aj _ _ _ q189) (@Cash.Proof.aj _ _ q187 _)) (@Cash.Proof.ajs _ _ q103 _) (@Cash.Proof.aj _ _ _ _))
                            have q198 := @Cash.Proof.right0 (Obj.El q2) _ q100 q190 q47 Cash.Proof.z q190 q112 (@Cash.Proof.azl (Obj.El q2) q4 q190)
                            have q199 := @Cash.Proof.cLeaf (Obj.El q2) q4 q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q200 := @Cash.Proof.both (Obj.El q2) _ q47 q155 q191 q186 q190 Cash.Proof.z q190 q198 q199 (@Cash.Proof.azr (Obj.El q2) q4 q190)
                            let q201 := Cash.Proof.node q46 q190
                            have q202 := @Cash.Proof.left1 (Obj.El q2) _ q46 q156 (Cash.Proof.node q191 q186) q190 q201 q200 (@Cash.Proof.aj (Obj.El q2) q4 q46 q190)
                            have q203 := Cash.Proof.both _ _ _ _ _ _ _ q202 q114 (@Cash.Proof.azr (Obj.El q2) q4 q201)
                            have q204 := @Cash.Proof.left0 (Obj.El q2) _ q160 q52 (Cash.Proof.node (Cash.Proof.node q191 q186) q103) q201 (Cash.Proof.node q201 q52) q203 (@Cash.Proof.aj (Obj.El q2) q4 q201 q52)
                            have q205 := @Cash.Proof.cLeaf (Obj.El q2) q4 q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q206 := Cash.Proof.both _ _ _ _ _ _ _ q205 q118 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
                            have q207 := @Cash.Proof.right0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) q189 q57 Cash.Proof.z q189 q119 (@Cash.Proof.azl (Obj.El q2) q4 q189)
                            have q208 := Cash.Proof.both _ _ _ _ _ _ _ q206 q207 (@Cash.Proof.azl (Obj.El q2) q4 q189)
                            have q209 := @Cash.Proof.aj (Obj.El q2) q4 q189 (Cash.Proof.node q201 q52)
                            have q217 := fun (q1 : ¬avg w qi1 < avg w qi2) => have q60 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 (Cash.Proof.negLT _ _ _ q1) :); have q123 := (fun (q7 : Cash.Proof.Holds Cash.Proof.Kind.gt q8) =>
                              have q110 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q89 (Cash.Proof.hmul _ _ _ _ _ q94 q7 q99) (Cash.Proof.left1 _ _ _ _ _ q107 q109) :);
                              have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q110 q121 :); (Cash.Proof.hfalse q122 :) :); have q131 := (fun (q126 : Cash.Proof.Holds Cash.Proof.Kind.gt q81) =>
                              have q129 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hadd _ _ _ _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q65 q69 q74) (@Cash.Proof.hmul _ _ _ _ _ q81 _ q79 q126 q88)
                              (@Cash.Proof.both _ _ q108 q100 _ q103 _ _ _ (@Cash.Proof.aj _ _ q108 _) (@Cash.Proof.aj _ _ q100 q103) (@Cash.Proof.aj _ _ _ _))) (Cash.Proof.hmul _ _ _ _ _ q94 q128 q99)
                              (Cash.Proof.left1 _ _ _ _ _ q107 q109) :); have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q129 q121 :); (Cash.Proof.hfalse q130 :) :); have q215 := (fun (q124 : Cash.Proof.Holds Cash.Proof.Kind.ge
                              (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => have q138 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q128 q124 q6) q137 :); have q213 := (fun (q132 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf
                              ⟨0, 1, 0⟩ q80)) => have q149 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q83 q132 q125) q148 :); have q166 := (Cash.Proof.hadd _ _ _ _ _ q60 (Cash.Proof.heqMul _ _ _ q149 q154)
                              (Cash.Proof.both _ _ _ _ _ _ _ q164 q161 q165) :); have q210 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q166 q197 (Cash.Proof.both _ _ _ _ _ _ _ q208 q204 q209) :);
                              have q211 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q210 (Cash.Proof.hmul _ _ _ _ _ q94 q128 q99) (@Cash.Proof.left1 _ _ q189 _ _ q190 _
                              (@Cash.Proof.both _ _ q201 q52 q101 q106 q190 _ q190 (@Cash.Proof.left0 _ _ q46 q190 q101 _ q190 q111 (@Cash.Proof.azl (Obj.El q2) q4 q190)) q116 (@Cash.Proof.azr (Obj.El q2) q4 q190))
                              (@Cash.Proof.aj _ _ q189 q190)) :); have q212 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q138 q143) q211 (@Cash.Proof.both _ _ _ _ q189 q190 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                              (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q212 :) :); (Or.elim (Cash.Proof.branchStrong _ _ q125) q131 q213 :) :);
                              (Or.elim (Cash.Proof.branchStrong _ _ q6) q123 q215 :)
                            exact Classical.byContradiction q217)

instance : Summator (w.E (g:=g)) where
  Valid _ := True
  valid_const _ := trivial
  valid_add _ _ := trivial
  valid_mul _ {_} _ := trivial
  mass := 1
  map_const _ := by rw [E_const, one_mul]
  map_add _ _ := by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 _ _
                     let q2 := E w fun i => qi1 i + qi2 i
                     let q3 := E w qi1 + E w qi2
                     have q5 := @Scale.instIsStrictOrderedRingR g
                     let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                     let q7 := Scale.res g (a w)
                     have q8 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre (qi1 Pin.a) 1 Cash.Proof.eps)
                     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q7 _ _ _ 1 q8) rfl
                     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q7) (@Cash.Proof.normAtom (Scale.R g) q6 (qi1 Pin.a)) q9
                     let q11 := Scale.res g (b w)
                     have q12 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre (qi1 Pin.b) 1 Cash.Proof.eps)
                     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q11 _ _ _ 1 q12) rfl
                     have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q11) (@Cash.Proof.normAtom (Scale.R g) q6 (qi1 Pin.b)) q13
                     have q15 := Cash.Proof.normAdd _ _ _ _ _ q10 q14 (@Cash.Proof.ajs _ _ _ _)
                     let q16 := Scale.res g (c w)
                     have q17 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre (qi1 Pin.c) 1 Cash.Proof.eps)
                     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q16 _ _ _ 1 q17) rfl
                     have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q16) (@Cash.Proof.normAtom (Scale.R g) q6 (qi1 Pin.c)) q18
                     have q20 := Cash.Proof.normAdd _ _ _ _ _ q15 q19 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                     have q21 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps)
                     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q7 _ _ _ 1 q21) rfl
                     have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q7) (@Cash.Proof.normAtom (Scale.R g) q6 (qi2 Pin.a)) q22
                     have q24 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps)
                     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q11 _ _ _ 1 q24) rfl
                     have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q11) (@Cash.Proof.normAtom (Scale.R g) q6 (qi2 Pin.b)) q25
                     have q27 := Cash.Proof.normAdd _ _ _ _ _ q23 q26 (@Cash.Proof.ajs _ _ _ _)
                     have q28 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps)
                     have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q16 _ _ _ 1 q28) rfl
                     have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q16) (@Cash.Proof.normAtom (Scale.R g) q6 (qi2 Pin.c)) q29
                     have q31 := Cash.Proof.normAdd _ _ _ _ _ q27 q30 (@Cash.Proof.ajs _ _ _ _)
                     have q32 := Cash.Proof.normAdd _ _ _ _ _ q20 q31 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.right0 _ _ _ _ _ _ _
                       (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                     have q33 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul _ _ q7 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q7) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (qi1 Pin.a))
                       (@Cash.Proof.normAtom (Scale.R g) q6 (qi2 Pin.a)) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ _ _ q22 q9 (@Cash.Proof.ajs _ _ _ _))) (@Cash.Proof.normMul _ _ q11 _ _ _ _ (@Cash.Proof.normAtom
                       (Scale.R g) q6 q11) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (qi1 Pin.b)) (@Cash.Proof.normAtom (Scale.R g) q6 (qi2 Pin.b)) (@Cash.Proof.ajs _ _ _ _))
                       (@Cash.Proof.mulR _ _ _ _ _ _ _ _ q25 q13 (@Cash.Proof.ajs _ _ _ _))) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                     have q34 := Cash.Proof.normAdd _ _ _ _ _ q33 (@Cash.Proof.normMul _ _ q16 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q16) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (qi1 Pin.c))
                       (@Cash.Proof.normAtom (Scale.R g) q6 (qi2 Pin.c)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ _ _ q18 q29 (@Cash.Proof.ajs _ _ _ _))) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _)
                       (@Cash.Proof.aj _ _ _ _))
                     have q35 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre q16 1 (Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q36 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre q16 1 (Cash.Proof.pre (qi1 Pin.c) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                     have q38 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre q11 1 (Cash.Proof.pre (qi1 Pin.b) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                     have q40 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre q11 1 (Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q41 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre q7 1 (Cash.Proof.pre (qi1 Pin.a) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                     have q43 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre q7 1 (Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                     have q45 := Cash.Proof.both _ _ _ _ _ _ _ q39 q44 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                     have q46 := Cash.Proof.normSub (E w qi1 + (q7 * qi2 Pin.a + q11 * qi2 Pin.b + q16 * qi2 Pin.c)) _ _ _ _ q32 (Cash.Proof.normNeg _ _ _ q34 q45) q45
                     have q47 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q46 q4
                     have q50 := fun (q48 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q34 (@Cash.Proof.normNeg _ _ _ _ _ q32 q45) q45) q48
                     have q52 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                     have q53 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q52
                     have q55 := fun (q51 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q54 := (Cash.Proof.hadd _ _ _ _ _ q51 q53 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q54 :)
                     have q58 := fun (q1 : ¬q2 = q3) => have q56 := (Or.resolve_left (Or.imp q47 q50 (Cash.Proof.neCases _ _ _ q1)) q55 :); have q57 := (Cash.Proof.hadd _ _ _ _ _ q56 (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl
                       (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q57 :)
                     exact Classical.byContradiction q58)
  map_mul _ {_} _ := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 _
                         let q2 := E w fun i => qi1 * qi2 i
                         have q4 := @Scale.instIsStrictOrderedRingR g
                         let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                         let q6 := Scale.res g (a w)
                         have q7 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps)
                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q7) rfl
                         have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q6) (@Cash.Proof.normAtom (Scale.R g) q5 (qi2 Pin.a)) q8
                         have q10 := @Cash.Proof.normAtom (Scale.R g) q5 (Scale.res g (b w))
                         have q11 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps)
                         have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Scale.res g (b w)) _ _ _ 1 q11) rfl
                         have q13 := Cash.Proof.normMul _ _ _ _ _ q10 (@Cash.Proof.normAtom (Scale.R g) q5 (qi2 Pin.b)) q12
                         have q14 := Cash.Proof.normAdd _ _ _ _ _ q9 q13 (@Cash.Proof.ajs _ _ _ _)
                         have q15 := @Cash.Proof.normAtom (Scale.R g) q5 (Scale.res g (c w))
                         have q16 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps)
                         have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Scale.res g (c w)) _ _ _ 1 q16) rfl
                         have q18 := Cash.Proof.normMul _ _ _ _ _ q15 (@Cash.Proof.normAtom (Scale.R g) q5 (qi2 Pin.c)) q17
                         have q19 := Cash.Proof.normAdd _ _ _ _ _ q14 q18 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                         let q20 := Cash.Proof.pre (Scale.res g (c w)) 1 (Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps)
                         have q21 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q5 q20)
                         have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 (@Eq.refl Bool true)
                         have q23 := Cash.Proof.preR q6 _ _ _ 1 (Cash.Proof.preL qi1 _ _ _ 1 q7)
                         have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                         let q25 := Cash.Proof.pre qi1 1 q20
                         let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                         let q27 := Cash.Proof.pre q6 1 (Cash.Proof.pre qi1 1 (Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps))
                         let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                         have q29 := Cash.Proof.mulR _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs (Scale.R g) q5 q26 q28)
                         let q30 := Cash.Proof.pre (Scale.res g (b w)) 1 (Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps)
                         have q31 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q5 q30)
                         have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 (@Eq.refl Bool true)
                         let q33 := Cash.Proof.pre qi1 1 q30
                         have q34 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.node q28 q26)
                         have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q19 (Cash.Proof.mulR _ _ _ _ _ _ q32 q29 q34)
                         have q36 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre qi1 1 (Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps))
                         have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q36) rfl
                         have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q7) rfl
                         have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 (qi2 Pin.a)) q38
                         have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q6) q39 q37
                         have q41 := Cash.Proof.preR qi1 _ _ _ 1 (Cash.Proof.preL (Scale.res g (b w)) _ _ _ 1 q11)
                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                         have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q11) rfl
                         have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 (qi2 Pin.b)) q43
                         have q45 := Cash.Proof.normAdd _ _ _ _ _ q40 (Cash.Proof.normMul _ _ _ _ _ q10 q44 q42) (@Cash.Proof.ajs _ _ q28 _)
                         have q46 := Cash.Proof.preR qi1 _ _ _ 1 (Cash.Proof.preL (Scale.res g (c w)) _ _ _ 1 q16)
                         have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                         have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q16) rfl
                         have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 (qi2 Pin.c)) q48
                         have q50 := Cash.Proof.normAdd _ _ _ _ _ q45 (Cash.Proof.normMul _ _ _ _ _ q15 q49 q47) (@Cash.Proof.left1 _ _ _ q28 q26 _ _ (@Cash.Proof.aj _ _ q28 q26) q34)
                         have q51 := @Cash.Proof.cLeaf (Scale.R g) q5 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q52 := @Cash.Proof.cLeaf (Scale.R g) q5 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q53 := @Cash.Proof.cLeaf (Scale.R g) q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q54 := @Cash.Proof.both (Scale.R g) _ q28 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) Cash.Proof.z Cash.Proof.z Cash.Proof.z q52 q53 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                         have q55 := Cash.Proof.both _ _ _ _ _ _ _ q51 q54 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                         have q56 := Cash.Proof.normSub _ _ _ _ _ q35 (Cash.Proof.normNeg _ _ _ q50 q55) q55
                         have q57 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (qi1 * E w qi2)) => Cash.Proof.certify _ _ _ _ q56 q3
                         have q60 := fun (q58 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 * E w qi2) q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q50 (@Cash.Proof.normNeg _ _ _ _ _ q35 q55) q55) q58
                         have q62 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                         have q63 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q62
                         have q65 := fun (q61 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q64 := (Cash.Proof.hadd _ _ _ _ _ q61 q63 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q64 :)
                         have q68 := fun (q1 : ¬q2 = qi1 * E w qi2) => have q66 := (Or.resolve_left (Or.imp q57 q60 (Cash.Proof.neCases _ _ _ q1)) q65 :); have q67 := (Cash.Proof.hadd _ _ _ _ _ q66 (@Cash.Proof.hz (Scale.R g) q5)
                           (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q67 :)
                         exact Classical.byContradiction q68)

instance : Ascend (w.E (g:=g)) (· ≤ ·) where
  lift _ {_ _} _ _ h := by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2 _ _
                            have q2 := @Scale.instIsStrictOrderedRingR g
                            let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                            let q4 := Cash.Proof.pre (qi1 Pin.b) 1 Cash.Proof.eps
                            have q5 := @Cash.Proof.cLeaf (Scale.R g) q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (qi1 Pin.b)) q5
                            let q7 := Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps
                            have q8 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                            have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (qi2 Pin.b)) q6 q8
                            have q10 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q9 (h Pin.b)
                            have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                              (@Cash.Proof.azr _ _ _)) (And.left (And.right (res_spec w g)))
                            let q12 := Scale.res g (b w)
                            have q13 := Cash.Proof.preR q12 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q4)
                            have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q13 rfl
                            have q15 := Cash.Proof.preR q12 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q7)
                            have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                            let q17 := Cash.Proof.pre q12 1 q4
                            let q18 := Cash.Proof.pre q12 1 q7
                            let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                            have q20 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q19
                            have q21 := Cash.Proof.hmul _ _ _ _ _ q10 q11 (Cash.Proof.mulL _ _ _ _ _ _ q14 q16 q20)
                            let q22 := Scale.res g (a w)
                            let q23 := Cash.Proof.pre (qi1 Pin.a) 1 Cash.Proof.eps
                            have q24 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q23)
                            have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                            have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 q22) (@Cash.Proof.normAtom (Scale.R g) q3 (qi1 Pin.a)) q25
                            have q27 := Cash.Proof.preL q12 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q4)
                            have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                            let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 1 Cash.Proof.eps)
                            let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                            have q31 := @Cash.Proof.normMul (Scale.R g) _ q12 (qi1 Pin.b) q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) q30 (@Cash.Proof.normAtom (Scale.R g) q3 q12) (@Cash.Proof.normAtom (Scale.R g) q3 (qi1 Pin.b)) q28
                            have q32 := Cash.Proof.normAdd _ _ _ _ _ q26 q31 (@Cash.Proof.aj _ _ _ q30)
                            let q33 := Scale.res g (c w)
                            let q34 := Cash.Proof.pre (qi1 Pin.c) 1 Cash.Proof.eps
                            have q35 := Cash.Proof.preL q33 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q34)
                            have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                            have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 q33) (@Cash.Proof.normAtom (Scale.R g) q3 (qi1 Pin.c)) q36
                            have q38 := Cash.Proof.normAdd _ _ _ _ _ q32 q37 (@Cash.Proof.left0 _ _ _ q30 _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ q30))
                            let q39 := Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps
                            have q40 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q39)
                            have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                            have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 q22) (@Cash.Proof.normAtom (Scale.R g) q3 (qi2 Pin.a)) q41
                            have q43 := Cash.Proof.preL q12 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q7)
                            have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                            have q45 := @Cash.Proof.normMul (Scale.R g) _ q12 (qi2 Pin.b) q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q19 (@Cash.Proof.normAtom (Scale.R g) q3 q12) (@Cash.Proof.normAtom (Scale.R g) q3 (qi2 Pin.b)) q44
                            have q46 := Cash.Proof.normAdd _ _ _ _ _ q42 q45 (@Cash.Proof.aj _ _ _ q19)
                            let q47 := Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps
                            have q48 := Cash.Proof.preL q33 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q47)
                            have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                            have q50 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 q33) (@Cash.Proof.normAtom (Scale.R g) q3 (qi2 Pin.c)) q49
                            have q51 := Cash.Proof.normAdd _ _ _ _ _ q46 q50 (@Cash.Proof.left0 _ _ _ q19 _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ q19))
                            have q52 := @Cash.Proof.cLeaf (Scale.R g) q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q53 := Cash.Proof.pre q33 1 q47
                            have q54 := @Cash.Proof.cLeaf (Scale.R g) q3 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q55 := Cash.Proof.pre q22 1 q39
                            have q56 := @Cash.Proof.cLeaf (Scale.R g) q3 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q57 := Cash.Proof.both _ _ _ _ _ _ _ q54 q56 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                            have q58 := Cash.Proof.both _ _ _ _ _ _ _ q57 q52 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                            let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
                            let q60 := Cash.Proof.node q30 q59
                            let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                            have q62 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q3 q30 q59) (@Cash.Proof.aj (Scale.R g) q3 q60 q61)
                            let q63 := Cash.Proof.node q60 q61
                            let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                            have q65 := Cash.Proof.right0 _ _ _ _ _ q62 (@Cash.Proof.aj (Scale.R g) q3 q63 q64)
                            let q66 := Cash.Proof.pre q33 1 q34
                            let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                            let q68 := Cash.Proof.pre q22 1 q23
                            let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                            have q70 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node q67 q69) (Cash.Proof.node q63 q64)
                            have q71 := Cash.Proof.normSub _ _ _ _ _ q38 (Cash.Proof.normNeg _ _ _ q51 q58) (Cash.Proof.left1 _ _ _ _ _ q65 q70)
                            have q73 := @Cash.Proof.cLeaf (Scale.R g) q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (qi1 Pin.c)) q73
                            have q75 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                            have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (qi2 Pin.c)) q74 q75
                            have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q76 (h Pin.c)
                            have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q33 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 q33) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
                              (Scale.R g) q3 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left (And.right (And.right (res_spec w g))))
                            have q79 := Cash.Proof.preR q33 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q47)
                            have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                            have q81 := Cash.Proof.preR q33 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q34)
                            have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q81 rfl
                            let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                            let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                            have q85 := Cash.Proof.mulL _ _ _ _ _ _ q80 q82 (@Cash.Proof.ajs (Scale.R g) q3 q83 q84)
                            have q86 := @Cash.Proof.cLeaf (Scale.R g) q3 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q87 := @Cash.Proof.left0 (Scale.R g) _ q67 q69 q84 Cash.Proof.z q69 q86 (@Cash.Proof.azl (Scale.R g) q3 q69)
                            have q88 := @Cash.Proof.cLeaf (Scale.R g) q3 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q89 := @Cash.Proof.left1 (Scale.R g) _ q30 q59 q83 Cash.Proof.z q30 q88 (@Cash.Proof.azr (Scale.R g) q3 q30)
                            let q90 := Cash.Proof.node q30 q61
                            have q91 := @Cash.Proof.left0 (Scale.R g) _ q60 q61 q83 q30 q90 q89 (@Cash.Proof.aj (Scale.R g) q3 q30 q61)
                            have q92 := Cash.Proof.left0 _ _ _ _ _ q91 (@Cash.Proof.aj (Scale.R g) q3 q90 q64)
                            have q93 := @Cash.Proof.aj (Scale.R g) q3 q69 (Cash.Proof.node q90 q64)
                            have q95 := @Cash.Proof.cLeaf (Scale.R g) q3 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (qi1 Pin.a)) q95
                            have q97 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
                            have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (qi2 Pin.a)) q96 q97
                            have q99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q98 (h Pin.a)
                            have q100 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q22 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 q22) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
                              (Scale.R g) q3 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left (res_spec w g))
                            have q101 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q39)
                            have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                            have q103 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q23)
                            have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q103 rfl
                            let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                            have q106 := @Cash.Proof.ajs (Scale.R g) q3 q105 (Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
                            have q107 := Cash.Proof.hmul _ _ _ _ _ q99 q100 (Cash.Proof.mulL _ _ _ _ _ _ q102 q104 q106)
                            have q108 := @Cash.Proof.cLeaf (Scale.R g) q3 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q109 := @Cash.Proof.cLeaf (Scale.R g) q3 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q110 := @Cash.Proof.left1 (Scale.R g) _ q30 q61 q105 Cash.Proof.z q30 q109 (@Cash.Proof.azr (Scale.R g) q3 q30)
                            have q111 := @Cash.Proof.left0 (Scale.R g) _ q90 q64 q105 q30 (Cash.Proof.node q30 q64) q110 (@Cash.Proof.aj (Scale.R g) q3 q30 q64)
                            have q112 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.node q30 q64)
                            have q115 := fun (q1 : ¬E w qi1 ≤ E w qi2) => have q72 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q71 (Cash.Proof.negLE _ _ _ q1) :); have q94 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q72
                              (Cash.Proof.hmul _ _ _ _ _ q77 q78 q85) (Cash.Proof.both _ _ _ _ _ _ _ q87 q92 q93) :); have q113 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q94 q107
                              (Cash.Proof.both _ _ _ _ _ _ _ q108 q111 q112) :); have q114 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q21 q113 (@Cash.Proof.both _ _ _ q19 q30 q64 _ _ _
                              (@Cash.Proof.cLeaf _ _ q17 _ _ rfl) q52 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q114 :)
                            exact Classical.byContradiction q115)

instance : Ascend (w.E (g:=g)) (· < ·) where
  lift _ {_ _} _ _ h := by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2 _ _
                            have q3 := @Scale.instIsStrictOrderedRingR g
                            let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                            let q5 := Scale.res g (b w)
                            let q6 := Cash.Proof.pre q5 1 Cash.Proof.eps
                            let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                            let q8 := Scale.res g (a w)
                            let q9 := Cash.Proof.pre (qi1 Pin.a) 1 Cash.Proof.eps
                            have q10 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q9)
                            have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                            have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q8) (@Cash.Proof.normAtom (Scale.R g) q4 (qi1 Pin.a)) q11
                            let q13 := Cash.Proof.pre (qi1 Pin.b) 1 Cash.Proof.eps
                            have q14 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q13)
                            have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                            have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q5) (@Cash.Proof.normAtom (Scale.R g) q4 (qi1 Pin.b)) q15
                            have q17 := Cash.Proof.normAdd _ _ _ _ _ q12 q16 (@Cash.Proof.aj _ _ _ _)
                            let q18 := Scale.res g (c w)
                            let q19 := Cash.Proof.pre (qi1 Pin.c) 1 Cash.Proof.eps
                            have q20 := Cash.Proof.preL q18 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q19)
                            have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                            have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q18) (@Cash.Proof.normAtom (Scale.R g) q4 (qi1 Pin.c)) q21
                            have q23 := Cash.Proof.normAdd _ _ _ _ _ q17 q22 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            let q24 := Cash.Proof.pre (qi2 Pin.a) 1 Cash.Proof.eps
                            have q25 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q24)
                            have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                            have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q8) (@Cash.Proof.normAtom (Scale.R g) q4 (qi2 Pin.a)) q26
                            let q28 := Cash.Proof.pre (qi2 Pin.b) 1 Cash.Proof.eps
                            have q29 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q28)
                            have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                            have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q5) (@Cash.Proof.normAtom (Scale.R g) q4 (qi2 Pin.b)) q30
                            have q32 := Cash.Proof.normAdd _ _ _ _ _ q27 q31 (@Cash.Proof.aj _ _ _ _)
                            let q33 := Cash.Proof.pre (qi2 Pin.c) 1 Cash.Proof.eps
                            have q34 := Cash.Proof.preL q18 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q33)
                            have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                            have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q18) (@Cash.Proof.normAtom (Scale.R g) q4 (qi2 Pin.c)) q35
                            have q37 := Cash.Proof.normAdd _ _ _ _ _ q32 q36 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            let q38 := Cash.Proof.pre q18 1 q33
                            have q39 := @Cash.Proof.cLeaf (Scale.R g) q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q40 := Cash.Proof.pre q8 1 q24
                            have q41 := @Cash.Proof.cLeaf (Scale.R g) q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q42 := Cash.Proof.both _ _ _ _ _ _ _ q39 q41 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            let q43 := Cash.Proof.pre q5 1 q28
                            have q44 := @Cash.Proof.cLeaf (Scale.R g) q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q45 := Cash.Proof.both _ _ _ _ _ _ _ q42 q44 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            let q46 := Cash.Proof.pre q5 1 q13
                            let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                            let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                            let q49 := Cash.Proof.node q47 q48
                            let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                            have q51 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q47 q48) (@Cash.Proof.aj (Scale.R g) q4 q49 q50)
                            let q52 := Cash.Proof.node q49 q50
                            let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
                            have q54 := Cash.Proof.right0 _ _ _ _ _ q51 (@Cash.Proof.aj (Scale.R g) q4 q52 q53)
                            let q55 := Cash.Proof.pre q18 1 q19
                            let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                            let q57 := Cash.Proof.pre q8 1 q9
                            let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                            let q59 := Cash.Proof.node q56 q58
                            let q60 := Cash.Proof.node q52 q53
                            have q61 := Cash.Proof.left1 _ _ _ _ _ q54 (@Cash.Proof.aj (Scale.R g) q4 q59 q60)
                            have q62 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q37 q45) q61
                            have q64 := @Cash.Proof.cLeaf (Scale.R g) q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (qi1 Pin.c)) q64
                            have q66 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                            have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (qi2 Pin.c)) q65 q66
                            have q68 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q67 (h Pin.c)
                            have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q18 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q18) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
                              (Scale.R g) q4 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left (And.right (And.right (res_spec w g))))
                            have q70 := Cash.Proof.preR q18 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q33)
                            have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                            have q72 := Cash.Proof.preR q18 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q19)
                            have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
                            let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                            let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                            have q76 := Cash.Proof.mulL _ _ _ _ _ _ q71 q73 (@Cash.Proof.ajs (Scale.R g) q4 q74 q75)
                            have q77 := @Cash.Proof.cLeaf (Scale.R g) q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q78 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (qi1 Pin.a)) q77
                            have q79 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                            have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (qi2 Pin.a)) q78 q79
                            have q81 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q80 (h Pin.a)
                            have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q8 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q8) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
                              (Scale.R g) q4 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left (res_spec w g))
                            have q83 := Cash.Proof.preR q8 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q24)
                            have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                            have q85 := Cash.Proof.preR q8 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q9)
                            have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q85 rfl
                            let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                            let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
                            have q89 := Cash.Proof.mulL _ _ _ _ _ _ q84 q86 (@Cash.Proof.ajs (Scale.R g) q4 q87 q88)
                            have q90 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q68 q69 q76) (Cash.Proof.hmul _ _ _ _ _ q81 q82 q89) (@Cash.Proof.both _ _ q75 q74 q88 q87 _ _ _
                              (@Cash.Proof.aj _ _ q75 q88) (@Cash.Proof.aj _ _ q74 q87) (@Cash.Proof.aj _ _ _ _))
                            have q91 := @Cash.Proof.cLeaf (Scale.R g) q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q92 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (qi1 Pin.b)) q91
                            have q93 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                            have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (qi2 Pin.b)) q92 q93
                            have q95 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q94 (h Pin.b)
                            have q96 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q13)
                            have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q96 rfl
                            have q98 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q28)
                            have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                            let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                            let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                            have q102 := Cash.Proof.mulL _ _ _ _ _ _ q97 q99 (@Cash.Proof.aj (Scale.R g) q4 q100 q101)
                            let q103 := Cash.Proof.node q100 q74
                            have q104 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q74 q100) (@Cash.Proof.aj (Scale.R g) q4 q103 q87)
                            let q105 := Cash.Proof.node q103 q87
                            have q106 := Cash.Proof.right0 _ _ _ _ _ q104 (@Cash.Proof.aj (Scale.R g) q4 q105 q101)
                            let q107 := Cash.Proof.node q75 q88
                            let q108 := Cash.Proof.node q105 q101
                            have q109 := Cash.Proof.left1 _ _ _ _ _ q106 (@Cash.Proof.aj (Scale.R g) q4 q107 q108)
                            have q111 := @Cash.Proof.cLeaf (Scale.R g) q4 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q112 := @Cash.Proof.cLeaf (Scale.R g) q4 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q113 := @Cash.Proof.both (Scale.R g) _ q56 q58 q75 q88 Cash.Proof.z Cash.Proof.z Cash.Proof.z q111 q112 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q114 := @Cash.Proof.cLeaf (Scale.R g) q4 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q115 := @Cash.Proof.cLeaf (Scale.R g) q4 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q116 := @Cash.Proof.both (Scale.R g) _ q47 q48 q100 q74 Cash.Proof.z Cash.Proof.z Cash.Proof.z q114 q115 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q117 := @Cash.Proof.cLeaf (Scale.R g) q4 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q118 := @Cash.Proof.both (Scale.R g) _ q49 q50 q103 q87 Cash.Proof.z Cash.Proof.z Cash.Proof.z q116 q117 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q119 := @Cash.Proof.cLeaf (Scale.R g) q4 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q120 := @Cash.Proof.both (Scale.R g) _ q52 q53 q105 q101 Cash.Proof.z Cash.Proof.z Cash.Proof.z q118 q119 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q121 := @Cash.Proof.both (Scale.R g) _ q59 q60 q107 q108 Cash.Proof.z Cash.Proof.z Cash.Proof.z q113 q120 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            let q126 := Cash.Proof.pre q8 1 Cash.Proof.eps
                            let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q126
                            have q128 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q129 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q5) q128 (@Cash.Proof.azr (Scale.R g) q4 q7)
                            have q130 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q129 (And.left (And.right (res_spec w g)))
                            have q135 := @Cash.Proof.cLeaf (Scale.R g) q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q136 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q33)
                            have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
                            have q138 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q19)
                            have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q138 rfl
                            let q140 := Cash.Proof.pre q5 1 q33
                            let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
                            let q142 := Cash.Proof.pre q5 1 q19
                            let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q142
                            have q144 := Cash.Proof.mulR _ _ _ _ _ _ q137 q139 (@Cash.Proof.aj (Scale.R g) q4 q141 q143)
                            have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q140) (@Eq.refl Bool true)
                            have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q142) (@Eq.refl Bool true)
                            have q148 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q140) (Cash.Proof.leaf ⟨1, 0, 0⟩ q142)
                            have q150 := @Cash.Proof.cLeaf (Scale.R g) q4 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q151 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q33)
                            have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
                            have q153 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q19)
                            have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q153 rfl
                            let q155 := Cash.Proof.pre q8 1 q33
                            let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
                            let q157 := Cash.Proof.pre q8 1 q19
                            let q158 := Cash.Proof.leaf ⟨0, 1, 0⟩ q157
                            have q159 := Cash.Proof.mulR _ _ _ _ _ _ q152 q154 (@Cash.Proof.ajs (Scale.R g) q4 q156 q158)
                            have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q157) (@Eq.refl Bool true)
                            have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q155) (@Eq.refl Bool true)
                            let q163 := Cash.Proof.leaf ⟨1, 0, 0⟩ q157
                            let q164 := Cash.Proof.leaf ⟨0, 1, 0⟩ q155
                            have q165 := Cash.Proof.mulL _ _ _ _ _ _ q161 q162 (@Cash.Proof.aj (Scale.R g) q4 q163 q164)
                            let q166 := Cash.Proof.node q48 q164
                            have q167 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q48 q164) (@Cash.Proof.aj (Scale.R g) q4 q47 q166)
                            let q168 := Cash.Proof.node q47 q166
                            have q169 := Cash.Proof.left0 _ _ _ _ _ q167 (@Cash.Proof.aj (Scale.R g) q4 q168 q50)
                            let q170 := Cash.Proof.node q168 q50
                            have q171 := Cash.Proof.left0 _ _ _ _ _ q169 (@Cash.Proof.aj (Scale.R g) q4 q170 q53)
                            let q172 := Cash.Proof.node q163 q56
                            have q173 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q56 q163) (@Cash.Proof.aj (Scale.R g) q4 q172 q58)
                            have q174 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q172 q58) (Cash.Proof.node q170 q53)
                            have q176 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ q8 q5 q127 q7 _ (@Cash.Proof.normAtom (Scale.R g) q4 q8) (@Cash.Proof.normAtom (Scale.R g) q4 q5) (@Cash.Proof.ajs _ _ q127 q7))
                              (@Cash.Proof.normAtom (Scale.R g) q4 q18) (@Cash.Proof.left1 _ _ q7 q127 _ _ _ (@Cash.Proof.aj _ _ q127 _) (@Cash.Proof.aj _ _ q7 _))
                            let q177 := Cash.Proof.pre q18 1 Cash.Proof.eps
                            have q178 := @Cash.Proof.cLeaf (Scale.R g) q4 q177 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q179 := Cash.Proof.both _ _ _ _ _ _ _ q150 q178 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q180 := Cash.Proof.both _ _ _ _ _ _ _ q135 q179 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q181 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q4) (Cash.Proof.normNeg _ _ _ q176 q180) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            have q182 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q181 (And.right (And.right (And.right (res_spec w g))))
                            have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps) rfl
                            have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q6) rfl
                            have q185 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q7
                            have q186 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q126) rfl
                            have q187 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q177) rfl
                            have q188 := Cash.Proof.mulL _ _ _ _ _ _ q186 q187 (@Cash.Proof.aj _ _ q127 _)
                            let q189 := Cash.Proof.leaf ⟨1, 0, 0⟩ q177
                            have q190 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q7) (Cash.Proof.node q127 q189)
                            have q191 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q183 q184 q185) q188 q190
                            have q192 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos (Scale.R g) q4 (⟨1, 0, 0⟩) rfl) (Cash.Proof.heqMul _ _ _ q182 q191) (@Cash.Proof.right0 _ _ _ _ _ q7 _ (@Cash.Proof.right0 _ _ _ q7 _ _ q7
                              (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ q7)) (@Cash.Proof.aj _ _ q7 _))
                            have q193 := Cash.Proof.mulL _ _ _ _ _ _ q152 q35 (@Cash.Proof.ajs (Scale.R g) q4 q156 q74)
                            have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
                            let q195 := Cash.Proof.node q158 q75
                            have q196 := @Cash.Proof.mulL (Scale.R g) _ q127 q189 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q158 q75 q195 q154 q194 (@Cash.Proof.aj (Scale.R g) q4 q158 q75)
                            have q197 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.node q74 q156) q195
                            let q198 := Cash.Proof.node q74 q143
                            have q199 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q143 q74) (@Cash.Proof.aj (Scale.R g) q4 q198 q156)
                            let q200 := Cash.Proof.node q198 q156
                            have q201 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q195 q141) q200
                            have q202 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q141 q195) q199 q201
                            have q203 := Cash.Proof.mulL _ _ _ _ _ _ q144 (Cash.Proof.mulR _ _ _ _ _ _ q193 q196 q197) q202
                            have q204 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q192 q68 q203
                            have q205 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q81 q82 q89) q204 (@Cash.Proof.both _ _ q88 q87 _ q200 _ _ _ (@Cash.Proof.right1 _ _ q195 q141 q88 _ _
                              (@Cash.Proof.aj _ _ q88 q141) (@Cash.Proof.aj _ _ q195 _)) (@Cash.Proof.ajs _ _ q87 q200) (@Cash.Proof.aj _ _ _ _))
                            have q206 := @Cash.Proof.right0 (Scale.R g) _ q74 q143 q48 Cash.Proof.z q143 q115 (@Cash.Proof.azl (Scale.R g) q4 q143)
                            have q207 := @Cash.Proof.cLeaf (Scale.R g) q4 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q208 := @Cash.Proof.both (Scale.R g) _ q48 q164 q198 q156 q143 Cash.Proof.z q143 q206 q207 (@Cash.Proof.azr (Scale.R g) q4 q143)
                            let q209 := Cash.Proof.node q47 q143
                            have q210 := @Cash.Proof.left1 (Scale.R g) _ q47 q166 q200 q143 q209 q208 (@Cash.Proof.aj (Scale.R g) q4 q47 q143)
                            have q211 := Cash.Proof.both _ _ _ _ _ _ _ q210 q117 (@Cash.Proof.azr (Scale.R g) q4 q209)
                            let q212 := Cash.Proof.node q209 q53
                            have q213 := @Cash.Proof.left0 (Scale.R g) _ q170 q53 (Cash.Proof.node q200 q87) q209 q212 q211 (@Cash.Proof.aj (Scale.R g) q4 q209 q53)
                            have q214 := @Cash.Proof.cLeaf (Scale.R g) q4 q157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q215 := @Cash.Proof.both (Scale.R g) _ q163 q56 q158 q75 Cash.Proof.z Cash.Proof.z Cash.Proof.z q214 q111 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                            have q216 := @Cash.Proof.right0 (Scale.R g) _ q88 q141 q58 Cash.Proof.z q141 q112 (@Cash.Proof.azl (Scale.R g) q4 q141)
                            have q217 := @Cash.Proof.both (Scale.R g) _ q172 q58 q195 (Cash.Proof.node q88 q141) Cash.Proof.z q141 q141 q215 q216 (@Cash.Proof.azl (Scale.R g) q4 q141)
                            have q218 := Cash.Proof.both _ _ _ _ _ _ _ q217 q213 (@Cash.Proof.aj (Scale.R g) q4 q141 q212)
                            have q226 := fun (q1 : ¬E w qi1 < E w qi2) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 (Cash.Proof.negLT _ _ _ q1) :); have q123 := (fun (q2 : Cash.Proof.Holds Cash.Proof.Kind.gt q7) =>
                              have q110 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q90 (Cash.Proof.hmul _ _ _ _ _ q95 q2 q102) q109 :); have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q63 q110 q121 :);
                              (Cash.Proof.hfalse q122 :) :); have q133 := (fun (q125 : Cash.Proof.Holds Cash.Proof.Kind.gt q127) => have q131 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hadd _ _ _ _ _ _ _
                              (Cash.Proof.hmul _ _ _ _ _ q68 q69 q76) (@Cash.Proof.hmul _ _ _ _ _ q127 _ q81 q125 q89) (@Cash.Proof.both _ _ q75 q74 q88 q87 q107 _ _ (@Cash.Proof.aj _ _ q75 q88) (@Cash.Proof.aj _ _ q74 q87)
                              (@Cash.Proof.aj _ _ q107 _))) (Cash.Proof.hmul _ _ _ _ _ q95 q130 q102) q109 :); have q132 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q63 q131 q121 :); (Cash.Proof.hfalse q132 :) :); have q224 := (fun
                              (q124 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) => have q145 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q130 q124 q135) q144 :); have q149 := (Cash.Proof.heqMul _ _ _ q145
                              (Cash.Proof.mulL _ _ _ _ _ _ q146 q147 q148) :); have q222 := (fun (q134 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q126)) => have q160 := (Cash.Proof.heqMul _ _ _
                              (Cash.Proof.heq _ _ q82 q134 q150) q159 :); have q175 := (Cash.Proof.hadd _ _ _ _ _ q63 (Cash.Proof.heqMul _ _ _ q160 q165) (Cash.Proof.both _ _ _ _ _ _ _ q173 q171 q174) :);
                              have q219 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q175 q205 q218 :); have q220 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q219
                              (Cash.Proof.hmul _ _ _ _ _ q95 q130 q102) (@Cash.Proof.left1 _ _ q141 q212 _ q143 _ (@Cash.Proof.both _ _ q209 q53 q100 q101 q143 _ q143 (@Cash.Proof.left0 _ _ q47 q143 q100 _ q143 q114 (@Cash.Proof.azl
                              (Scale.R g) q4 q143)) q119 (@Cash.Proof.azr (Scale.R g) q4 q143)) (@Cash.Proof.aj (Scale.R g) q4 q141 q143)) :); have q221 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q149 q220
                              (@Cash.Proof.both _ _ _ _ q141 q143 _ _ _ (@Cash.Proof.cLeaf _ _ q140 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q142 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) :);
                              (Cash.Proof.hfalse q221 :) :); (Or.elim (@Cash.Proof.branchStrong _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q133 q222 :) :);
                              (Or.elim (@Cash.Proof.branchStrong _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q123 q224 :)
                            exact Classical.byContradiction q226)

set_option maxHeartbeats 4000000 in
instance (k : ℝˢ) : Ascend w.avg (AlmostLE k) where
  lift _ {_ _} _ _ h :=
    .add (.add ((h .a).mul_left_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := fun (q1 : ¬0 ≤ a w) => q1 (@And.left _ _ (@spec w))
                                            exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                      let q5 := Tropic.Step.one q4
                                                                                      have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                      let q9 := a w + b w + c w
                                                                                      let q10 := Tropic.Op.sub q4 q9 q5
                                                                                      let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => a w) fun h => b w))
                                                                                                                         (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => a w + b w) fun h => c w) (Tropic.fork q4 5 (fun h => q9) fun h => q10)) }
                                                                                      have q12 := Tropic.spot_intro q4 q11 3 (a w + b w) 15 rfl rfl
                                                                                      have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (@Eq.refl (Obj.El
                                                                                        (fixed ℝ)) q9)
                                                                                      have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q5)
                                                                                      have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                                      have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) _ _
                                                                                        (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) rfl)) _ q15
                                                                                      have q19 := Tropic.Lin.ofGood _ _ true (a w) false _ _ (Tropic.spot_intro q4 q11 2 (b w) 15 rfl rfl) (And.left (@And.right _ _ (@spec w)))
                                                                                      have q20 := And.left (@And.right _ _ (@And.right _ _ (@spec w)))
                                                                                      have q21 := Tropic.Lin.ofGood _ _ true (a w) false _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) q20
                                                                                      have q22 := And.right (@And.right _ _ (@And.right _ _ (@spec w)))
                                                                                      have q23 := @Iff.mp (q9 = 1) (Tropic.Good q4 false false q10) (Tropic.Op.eqSub q4 q9 q5) q22
                                                                                      have q24 := Tropic.Lin.ofGood q4 q11 true (a w) true q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl)
                                                                                        (Tropic.Step.of_zero _ _ true q23)
                                                                                      have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q24
                                                                                      have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q19 _ q25
                                                                                      have q33 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                                                                      have q35 := fun (q1 : ¬Grow k (a w) 1) => have q29 := (fun (q27 : Tropic.Good q4 true true (a w)) => have q28 := (Tropic.Step.sign_zero q4 (a w)
                                                                                        (@And.left _ _ (@spec w)) q27 :); (Tropic.Step.cmp_z q4 k (a w) q5 q1 q28 :) :); have q31 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (a w) q5) =>
                                                                                        have q17 := (Tropic.Lin.ofSmall q4 q11 true (a w) true q5 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) q8 :);
                                                                                        have q18 := (@Tropic.Lin.plus.{0} q4 q11 true (a w) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (a w) _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q17 :);
                                                                                        (Tropic.Lin.finish q4 q11 true (a w) true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q26) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q29 :) :);
                                                                                        have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 (a w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl)
                                                                                        (Classical.byContradiction q31) (Tropic.Step.cmp_z q4 k (a w) q5 q1) (Tropic.Mag.twoMark q4 k) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                        (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (a w) 15 rfl rfl) q1 q7 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                                                                                      exact Classical.byContradiction q35)))
      ((h .b).mul_left_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := fun (q1 : ¬0 ≤ b w) => q1 (@And.left _ _ (@And.right _ _ (@spec w)))
                                   exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                             let q5 := Tropic.Step.one q4
                                                                             have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                             let q9 := a w + b w + c w
                                                                             let q10 := Tropic.Op.sub q4 q9 q5
                                                                             let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => b w) fun h => a w))
                                                                                                                (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => a w + b w) fun h => c w) (Tropic.fork q4 5 (fun h => q9) fun h => q10)) }
                                                                             have q12 := Tropic.spot_intro q4 q11 3 (a w + b w) 15 rfl rfl
                                                                             have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (@Eq.refl (Obj.El
                                                                               (fixed ℝ)) q9)
                                                                             have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _
                                                                               (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q5)
                                                                             have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                             have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _
                                                                               (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) rfl)) _ q15
                                                                             have q19 := Tropic.Lin.ofGood _ _ true (b w) false _ _ (Tropic.spot_intro q4 q11 2 (a w) 15 rfl rfl) (And.left (spec w))
                                                                             have q20 := Tropic.Lin.ofGood _ _ true (b w) false _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) (@And.left _ _ (@And.right _ _ (@And.right _ _ (spec w))))
                                                                             have q21 := @Iff.mp (q9 = 1) (Tropic.Good q4 false false q10) (Tropic.Op.eqSub q4 q9 q5) (@And.right _ _ (@And.right _ _ (@And.right _ _ (spec w))))
                                                                             have q22 := Tropic.Lin.ofGood q4 q11 true (b w) true q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl)
                                                                               (Tropic.Step.of_zero _ _ true q21)
                                                                             have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q22
                                                                             have q24 := Tropic.Lin.plus q4 q11 true (b w) (Tropic.Pack.spot (Nat.pow 15 2)) q19 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 15 6)))) q23
                                                                             have q31 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                                                             have q33 := fun (q1 : ¬Grow k (b w) 1) => have q27 := (fun (q25 : Tropic.Good q4 true true (b w)) => have q26 := (Tropic.Step.sign_zero q4 (b w) (@And.left _ _
                                                                               (@And.right _ _ (spec w))) q25 :); (Tropic.Step.cmp_z q4 k (b w) q5 q1 q26 :) :); have q29 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (b w) q5) =>
                                                                               have q17 := (Tropic.Lin.ofSmall q4 q11 true (b w) true q5 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) q8 :);
                                                                               have q18 := (@Tropic.Lin.plus.{0} q4 q11 true (b w) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                               (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true
                                                                               (b w) _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q17 :); (Tropic.Lin.finish q4 q11 true (b w) true (Tropic.Pack.spot (Nat.pow 15 1))
                                                                               (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q24) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q27 :) :);
                                                                               have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 (b w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl)
                                                                               (Classical.byContradiction q29) (Tropic.Step.cmp_z q4 k (b w) q5 q1) (Tropic.Mag.twoMark q4 k) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                               (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (b w) 15 rfl rfl) q1 q7 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                             exact Classical.byContradiction q33)))) (
                                                     (h .c).mul_left_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 have q2 := And.left (@And.right _ _ (@And.right _ _ (@spec w)))
                                                                                 exact Classical.byContradiction (fun (q1 : ¬0 ≤ c w) => q1 q2))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                                                       let q5 := Tropic.Step.one q4
                                                                                                                                                       have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                                                                                       let q9 := a w + b w + c w
                                                                                                                                                       let q10 := Tropic.Op.sub q4 q9 q5
                                                                                                                                                       let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => c w) fun h => a w)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => b w) fun h => a w + b w) (Tropic.fork q4 5 (fun h => q9) fun h => q10)) }
                                                                                                                                                       have q12 := Tropic.spot_intro q4 q11 4 (a w + b w) 15 rfl rfl
                                                                                                                                                       have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q9)
                                                                                                                                                       have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q5)
                                                                                                                                                       have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                                                                                                       have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) rfl)) _ q15
                                                                                                                                                       have q19 := Tropic.Lin.ofGood _ _ true (c w) false _ _ (Tropic.spot_intro q4 q11 2 (a w) 15 rfl rfl) (And.left (spec w))
                                                                                                                                                       have q20 := Tropic.Lin.ofGood _ _ true (c w) false _ _ (Tropic.spot_intro q4 q11 3 (b w) 15 rfl rfl) (And.left (@And.right _ _ (spec w)))
                                                                                                                                                       have q21 := @Iff.mp (q9 = 1) (Tropic.Good q4 false false q10) (Tropic.Op.eqSub q4 q9 q5) (@And.right _ _ (@And.right _ _ (@And.right _ _ (spec w))))
                                                                                                                                                       have q22 := Tropic.Lin.ofGood q4 q11 true (c w) true q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) (Tropic.Step.of_zero _ _ true q21)
                                                                                                                                                       have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q22
                                                                                                                                                       have q24 := Tropic.Lin.plus q4 q11 true (c w) (Tropic.Pack.spot (Nat.pow 15 2)) q19 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q23
                                                                                                                                                       have q31 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                                                                                                                                       have q33 := fun (q1 : ¬Grow k (c w) 1) => have q27 := (fun (q25 : Tropic.Good q4 true true (c w)) => have q26 := (Tropic.Step.sign_zero q4 (c w) (@And.left _ _ (@And.right _ _ (@And.right _ _ (spec w)))) q25 :); (Tropic.Step.cmp_z q4 k (c w) q5 q1 q26 :) :); have q29 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (c w) q5) => have q17 := (Tropic.Lin.ofSmall q4 q11 true (c w) true q5 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) q8 :); have q18 := (@Tropic.Lin.plus.{0} q4 q11 true (c w) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (c w) _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q17 :); (Tropic.Lin.finish q4 q11 true (c w) true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q24) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q27 :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z q4 k (c w) q5 q1) (Tropic.Mag.twoMark q4 k) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (c w) 15 rfl rfl) q1 q7 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                                                                                                       exact Classical.byContradiction q33)))

set_option maxHeartbeats 4000000 in
instance (k : ℝˢ) : Ascend w.avg (AlmostEq k) where
  lift _ {_ _} _ _ h :=
    .add (.add ((h .a).mul_left (by (set_option backward.isDefEq.respectTransparency false in
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     let q5 := Tropic.Step.one q4
                                     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                     let q9 := a w + b w + c w
                                     let q10 := Tropic.Op.sub q4 q9 q5
                                     let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => a w) fun h => b w)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                                       a w + b w) fun h => c w) (Tropic.fork q4 5 (fun h => q9) fun h => q10)) }
                                     have q12 := Tropic.spot_intro q4 q11 3 (a w + b w) 15 rfl rfl
                                     have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q9)
                                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q5)
                                     have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                     have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _
                                       (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) rfl)) _ q15
                                     have q19 := Tropic.Lin.ofGood _ _ true (a w) false _ _ (Tropic.spot_intro q4 q11 2 (b w) 15 rfl rfl) (And.left (@And.right _ _ (@spec w)))
                                     have q20 := And.left (@And.right _ _ (@And.right _ _ (@spec w)))
                                     have q21 := Tropic.Lin.ofGood _ _ true (a w) false _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) q20
                                     have q22 := And.right (@And.right _ _ (@And.right _ _ (@spec w)))
                                     have q23 := @Iff.mp (q9 = 1) (Tropic.Good q4 false false q10) (Tropic.Op.eqSub q4 q9 q5) q22
                                     have q24 := Tropic.Lin.ofGood q4 q11 true (a w) true q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) (Tropic.Step.of_zero _ _ true q23)
                                     have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q24
                                     have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q19 _ q25
                                     have q33 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                     have q35 := fun (q1 : ¬Grow k (a w) 1) => have q29 := (fun (q27 : Tropic.Good q4 true true (a w)) => have q28 := (Tropic.Step.sign_zero q4 (a w) (@And.left _ _ (@spec w)) q27 :); (Tropic.Step.cmp_z q4 k
                                       (a w) q5 q1 q28 :) :); have q31 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (a w) q5) => have q17 := (Tropic.Lin.ofSmall q4 q11 true (a w) true q5 (Tropic.Pack.spot (Nat.pow 15 0))
                                       (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) q8 :); have q18 := (@Tropic.Lin.plus.{0} q4 q11 true (a w) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                       (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (a w) _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q17 :);
                                       (Tropic.Lin.finish q4 q11 true (a w) true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q26) 0
                                       (@Tropic.checked q4 q11 _ 15 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 (a w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl)
                                       (Classical.byContradiction q31) (Tropic.Step.cmp_z q4 k (a w) q5 q1) (Tropic.Mag.twoMark q4 k) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _
                                       (Tropic.spot_intro q4 q11 1 (a w) 15 rfl rfl) q1 q7 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                                     exact Classical.byContradiction q35))) ((h .b).mul_left (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                  let q5 := Tropic.Step.one q4
                                                                                                  have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                                  let q9 := a w + b w + c w
                                                                                                  let q10 := Tropic.Op.sub q4 q9 q5
                                                                                                  let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => b w) fun h =>
                                                                                                                                     a w)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => a w + b w) fun h => c w) (Tropic.fork q4 5 (fun h =>
                                                                                                    q9) fun h => q10)) }
                                                                                                  have q12 := Tropic.spot_intro q4 q11 3 (a w + b w) 15 rfl rfl
                                                                                                  have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl)
                                                                                                    (@Eq.refl (Obj.El (fixed ℝ)) q9)
                                                                                                  have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q5)
                                                                                                  have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                                                  have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _
                                                                                                    (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) rfl)) _ q15
                                                                                                  have q19 := Tropic.Lin.ofGood _ _ true (b w) false _ _ (Tropic.spot_intro q4 q11 2 (a w) 15 rfl rfl) (And.left (spec w))
                                                                                                  have q20 := Tropic.Lin.ofGood _ _ true (b w) false _ _ (Tropic.spot_intro q4 q11 4 (c w) 15 rfl rfl) (@And.left _ _ (@And.right _ _
                                                                                                    (@And.right _ _ (spec w))))
                                                                                                  have q21 := @Iff.mp (q9 = 1) (Tropic.Good q4 false false q10) (Tropic.Op.eqSub q4 q9 q5) (@And.right _ _ (@And.right _ _ (@And.right _ _
                                                                                                    (spec w))))
                                                                                                  have q22 := Tropic.Lin.ofGood q4 q11 true (b w) true q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl)
                                                                                                    (Tropic.Step.of_zero _ _ true q21)
                                                                                                  have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q22
                                                                                                  have q24 := Tropic.Lin.plus q4 q11 true (b w) (Tropic.Pack.spot (Nat.pow 15 2)) q19 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q23
                                                                                                  have q31 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                                                                                  have q33 := fun (q1 : ¬Grow k (b w) 1) => have q27 := (fun (q25 : Tropic.Good q4 true true (b w)) => have q26 := (Tropic.Step.sign_zero q4
                                                                                                    (b w) (@And.left _ _ (@And.right _ _ (spec w))) q25 :); (Tropic.Step.cmp_z q4 k (b w) q5 q1 q26 :) :); have q29 := (fun (q8 : ¬Tropic.Cmp q4
                                                                                                    (Tropic.Step.two q4) (b w) q5) => have q17 := (Tropic.Lin.ofSmall q4 q11 true (b w) true q5 (Tropic.Pack.spot (Nat.pow 15 0))
                                                                                                    (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) q8 :); have q18 := (@Tropic.Lin.plus.{0} q4 q11 true (b w) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))
                                                                                                    (Tropic.Lin.ofZero _ _ true (b w) _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q17 :); (Tropic.Lin.finish q4 q11 true
                                                                                                    (b w) true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))
                                                                                                    (Tropic.Lin.plus _ _ _ _ _ q18 _ q24) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q27 :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q4 q11 1 (b w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) (Classical.byContradiction q29)
                                                                                                    (Tropic.Step.cmp_z q4 k (b w) q5 q1) (Tropic.Mag.twoMark q4 k) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (b w) 15 rfl rfl) q1 q7 _ q30 q31 :);
                                                                                                    (Tropic.Mag.finish _ _ q32 :)
                                                                                                  exact Classical.byContradiction q33))))
      ((h .c).mul_left (by (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := Tropic.Step.one q4
                            have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                            let q9 := a w + b w + c w
                            let q10 := Tropic.Op.sub q4 q9 q5
                            let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => c w) fun h => a w)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => b w) fun h =>
                              a w + b w) (Tropic.fork q4 5 (fun h => q9) fun h => q10)) }
                            have q12 := Tropic.spot_intro q4 q11 4 (a w + b w) 15 rfl rfl
                            have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q9)
                            have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q5)
                            have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                            have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _
                              (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) rfl)) _ q15
                            have q19 := Tropic.Lin.ofGood _ _ true (c w) false _ _ (Tropic.spot_intro q4 q11 2 (a w) 15 rfl rfl) (And.left (spec w))
                            have q20 := Tropic.Lin.ofGood _ _ true (c w) false _ _ (Tropic.spot_intro q4 q11 3 (b w) 15 rfl rfl) (And.left (@And.right _ _ (spec w)))
                            have q21 := @Iff.mp (q9 = 1) (Tropic.Good q4 false false q10) (Tropic.Op.eqSub q4 q9 q5) (@And.right _ _ (@And.right _ _ (@And.right _ _ (spec w))))
                            have q22 := Tropic.Lin.ofGood q4 q11 true (c w) true q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) (Tropic.Step.of_zero _ _ true q21)
                            have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q22
                            have q24 := Tropic.Lin.plus q4 q11 true (c w) (Tropic.Pack.spot (Nat.pow 15 2)) q19 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q23
                            have q31 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                            have q33 := fun (q1 : ¬Grow k (c w) 1) => have q27 := (fun (q25 : Tropic.Good q4 true true (c w)) => have q26 := (Tropic.Step.sign_zero q4 (c w) (@And.left _ _ (@And.right _ _ (@And.right _ _ (spec w)))) q25 :);
                              (Tropic.Step.cmp_z q4 k (c w) q5 q1 q26 :) :); have q29 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (c w) q5) => have q17 := (Tropic.Lin.ofSmall q4 q11 true (c w) true q5 (Tropic.Pack.spot (Nat.pow 15 0))
                              (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) q8 :); have q18 := (@Tropic.Lin.plus.{0} q4 q11 true (c w) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                              (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                              (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true (c w) _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q17 :); (Tropic.Lin.finish q4 q11 true (c w) true
                              (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q24) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q27 :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q11 1 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z q4 k (c w) q5 q1) (Tropic.Mag.twoMark q4 k) :);
                              have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (c w) 15 rfl rfl) q1 q7 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                            exact Classical.byContradiction q33)))

set_option maxHeartbeats 4000000 in
theorem E_approx (f : Pin → g.R) :
    (w.E f).val =ₐ[g.v] w.avg (fun p => (f p).val) := by
  unfold E avg avg3
  push_cast
  apply AlmostEq.add
  · apply AlmostEq.add
    · exact AlmostEq.mul_right (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := Scale.R.val (Scale.res g (a w))
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 := Tropic.Step.one q5
                                    let q8 := a w - q2
                                    let q10 := Tropic.Step.two q5
                                    let q11 := q2 - a w
                                    let q12 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => a w) (Tropic.fork q5 2 (fun h => q8) (Tropic.fork q5 3 (fun h => q11)
                                                                       fun h => q2))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => b w) fun h => a w + b w) (Tropic.fork q5 7 (fun h => c w) (Tropic.fork q5 8 (fun h => a w + b w + c w)
                                      fun h => Tropic.Op.sub q5 (a w + b w + c w) q6))) }
                                    have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (a w) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2
                                      (a w))
                                    have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 2 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (a w) 15 rfl rfl) (Tropic.Op.subRow q5
                                      (a w) q2)
                                    have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                                    have q22 := fun (q20 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
                                    have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 7 _ 15 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl) rfl)) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q6))
                                    have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (Tropic.spot_intro q5 q12 1 (a w) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 5 _ 15 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q12 6 _ 15 rfl rfl) rfl)) _ q32
                                    have q36 := Tropic.Lin.ofGood _ _ true (a w) false _ _ (Tropic.spot_intro q5 q12 5 (b w) 15 rfl rfl) (@And.left _ _ (@And.right _ _ (@spec w)))
                                    have q37 := And.left (@And.right _ _ (@And.right _ _ (@spec w)))
                                    have q38 := Tropic.Lin.ofGood _ _ true (a w) false _ _ (Tropic.spot_intro q5 q12 7 (c w) 15 rfl rfl) q37
                                    have q39 := And.right (@And.right _ _ (@And.right _ _ (@spec w)))
                                    have q40 := @Iff.mp (a w + b w + c w = 1) (Tropic.Good q5 false false (Tropic.Op.sub q5 (a w + b w + c w) q6)) (@Tropic.Op.eqSub q5 _ q6) q39
                                    have q41 := Tropic.Lin.ofGood _ _ _ (a w) _ _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q40)
                                    have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q41
                                    have q43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q36 _ q42
                                    have q50 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                    have q52 := fun (q1 : ¬AlmostEq (Scale.v g) q2 (a w)) => have q19 := (fun (q18 : ¬Tropic.Cmp q5 (Scale.v g) q6 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q19) q22 :); have q25 := (fun (q9 : ¬Tropic.Cmp q5 q10 q11 q8) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 2 q8 15 rfl rfl) q9 :);
                                      have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q15) (Tropic.Pack.spot (Nat.pow 15 2)) q16 :); (Tropic.Lin.finish q5 q12 false q11 true (Tropic.Pack.spot (Nat.pow 15 3))
                                      (@Tropic.spot_intro q5 _ 3 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 2))) q17 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) q23 :) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q25) q23 :); have q28 := (fun (q7 : ¬Tropic.Cmp q5 (Scale.v g) q6 q8) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 q8 15 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 _ 0 q6 15 rfl rfl) q7 q26 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ _ q6 _ (@Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) q11 _
                                      (Tropic.spot_intro q5 q12 3 q11 15 rfl rfl) (Classical.byContradiction q19) q22 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q10 q11 _ (Tropic.spot_intro q5 q12 3 q11 15 rfl rfl) q8 _
                                      (Tropic.spot_intro q5 q12 2 q8 15 rfl rfl) (Classical.byContradiction q25) q23 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q30 := (fun
                                      (q3 : Tropic.Cmp q5 (Scale.v g) (a w) q6) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q6 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g _) q3) (Classical.byContradiction q28) :);
                                      have q46 := (fun (q44 : Tropic.Good q5 true true (a w)) => have q45 := (Tropic.Step.sign_zero q5 (a w) (@And.left _ _ (@spec w)) q44 :); (Tropic.Step.cmp_z _ _ _ _ q30 q45 :) :); have q48 := (fun
                                      (q31 : ¬Tropic.Cmp q5 q10 (a w) q6) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) q31 :); have q35 := (Tropic.Lin.plus _ _ _ _ _
                                      (Tropic.Lin.ofZero _ _ true (a w) _ q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q34 :); (Tropic.Lin.finish q5 q12 true (a w) true (Tropic.Pack.spot (Nat.pow 15 1))
                                      (Tropic.spot_intro q5 q12 1 (a w) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                      (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                      (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q43) 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) q46 :) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q12 1 (a w) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                                      have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (a w) 15 rfl rfl) q30 q22 _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                    exact Classical.byContradiction q52)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q2 := fun (q1 : ¬Grow (Scale.v g) (Scale.R.val (f Pin.a)) 1) => q1 (@Scale.R.mod g (f Pin.a))
                                                                               exact Classical.byContradiction q2))
    · exact AlmostEq.mul_right (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := Scale.R.val (Scale.res g (b w))
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 := Tropic.Step.one q5
                                    let q8 := b w - q2
                                    let q10 := Tropic.Step.two q5
                                    let q11 := q2 - b w
                                    let q12 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => b w) (Tropic.fork q5 2 (fun h => q8) (Tropic.fork q5 3 (fun h => q11)
                                                                       fun h => q2))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => a w) fun h => a w + b w) (Tropic.fork q5 7 (fun h => c w) (Tropic.fork q5 8 (fun h => a w + b w + c w)
                                      fun h => Tropic.Op.sub q5 (a w + b w + c w) q6))) }
                                    have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (b w) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2
                                      (b w))
                                    have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 2 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (b w) 15 rfl rfl) (Tropic.Op.subRow q5
                                      (b w) q2)
                                    have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                                    have q22 := fun (q20 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
                                    have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 7 _ 15 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl) rfl)) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q6))
                                    have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 5 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (b w) 15 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q12 6 _ 15 rfl rfl) rfl)) _ q32
                                    have q36 := Tropic.Lin.ofGood _ _ true (b w) false _ _ (Tropic.spot_intro q5 q12 5 (a w) 15 rfl rfl) (@And.left _ _ (@spec w))
                                    have q37 := And.left (@And.right _ _ (@And.right _ _ (@spec w)))
                                    have q38 := Tropic.Lin.ofGood _ _ true (b w) false _ _ (Tropic.spot_intro q5 q12 7 (c w) 15 rfl rfl) q37
                                    have q39 := And.right (@And.right _ _ (@And.right _ _ (@spec w)))
                                    have q40 := @Iff.mp (a w + b w + c w = 1) (Tropic.Good q5 false false (Tropic.Op.sub q5 (a w + b w + c w) q6)) (@Tropic.Op.eqSub q5 _ q6) q39
                                    have q41 := Tropic.Lin.ofGood _ _ _ (b w) _ _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q40)
                                    have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q41
                                    have q43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q36 _ q42
                                    have q50 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                    have q52 := fun (q1 : ¬AlmostEq (Scale.v g) q2 (b w)) => have q19 := (fun (q18 : ¬Tropic.Cmp q5 (Scale.v g) q6 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q19) q22 :); have q25 := (fun (q9 : ¬Tropic.Cmp q5 q10 q11 q8) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 2 q8 15 rfl rfl) q9 :);
                                      have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q15) (Tropic.Pack.spot (Nat.pow 15 2)) q16 :); (Tropic.Lin.finish q5 q12 false q11 true (Tropic.Pack.spot (Nat.pow 15 3))
                                      (@Tropic.spot_intro q5 _ 3 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 2))) q17 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) q23 :) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q25) q23 :); have q28 := (fun (q7 : ¬Tropic.Cmp q5 (Scale.v g) q6 q8) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 q8 15 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 _ 0 q6 15 rfl rfl) q7 q26 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ _ q6 _ (@Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) q11 _
                                      (Tropic.spot_intro q5 q12 3 q11 15 rfl rfl) (Classical.byContradiction q19) q22 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q10 q11 _ (Tropic.spot_intro q5 q12 3 q11 15 rfl rfl) q8 _
                                      (Tropic.spot_intro q5 q12 2 q8 15 rfl rfl) (Classical.byContradiction q25) q23 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q30 := (fun
                                      (q3 : Tropic.Cmp q5 (Scale.v g) (b w) q6) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q6 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g _) q3) (Classical.byContradiction q28) :);
                                      have q46 := (fun (q44 : Tropic.Good q5 true true (b w)) => have q45 := (Tropic.Step.sign_zero q5 (b w) (@And.left _ _ (@And.right _ _ (@spec w))) q44 :); (Tropic.Step.cmp_z _ _ _ _ q30 q45 :) :);
                                      have q48 := (fun (q31 : ¬Tropic.Cmp q5 q10 (b w) q6) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) q31 :); have q35 := (Tropic.Lin.plus _ _ _ _ _
                                      (Tropic.Lin.ofZero _ _ true (b w) _ q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q34 :); (Tropic.Lin.finish q5 q12 true (b w) true (Tropic.Pack.spot (Nat.pow 15 1))
                                      (Tropic.spot_intro q5 q12 1 (b w) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                      (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                      (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q43) 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) q46 :) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q12 1 (b w) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                                      have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (b w) 15 rfl rfl) q30 q22 _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                    exact Classical.byContradiction q52)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q2 := fun (q1 : ¬Grow (Scale.v g) (Scale.R.val (f Pin.b)) 1) => q1 (@Scale.R.mod g (f Pin.b))
                                                                               exact Classical.byContradiction q2))
  · exact AlmostEq.mul_right (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Scale.R.val (Scale.res g (c w))
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := Tropic.Step.one q5
                                  let q8 := c w - q2
                                  let q10 := Tropic.Step.two q5
                                  let q11 := q2 - c w
                                  let q12 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c w) (Tropic.fork q5 2 (fun h => q8) (Tropic.fork q5 3 (fun h => q11) fun h =>
                                                                     q2))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => a w) fun h => b w) (Tropic.fork q5 7 (fun h => a w + b w) (Tropic.fork q5 8 (fun h => a w + b w + c w) fun h =>
                                    Tropic.Op.sub q5 (a w + b w + c w) q6))) }
                                  have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (c w) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2
                                    (c w))
                                  have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 2 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (c w) 15 rfl rfl) (Tropic.Op.subRow q5 (c w) q2)
                                  have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                                  have q22 := fun (q20 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
                                  have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 7 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (c w) 15 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl) rfl)) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q6))
                                  have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 6 _ 15 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 q12 7 _ 15 rfl rfl) rfl)) _ q32
                                  have q36 := Tropic.Lin.ofGood _ _ true (c w) false _ _ (Tropic.spot_intro q5 q12 5 (a w) 15 rfl rfl) (@And.left _ _ (@spec w))
                                  have q37 := Tropic.Lin.ofGood _ _ true (c w) false _ _ (Tropic.spot_intro q5 q12 6 (b w) 15 rfl rfl) (@And.left _ _ (@And.right _ _ (@spec w)))
                                  have q38 := And.right (@And.right _ _ (@And.right _ _ (@spec w)))
                                  have q39 := @Iff.mp (a w + b w + c w = 1) (Tropic.Good q5 false false (Tropic.Op.sub q5 (a w + b w + c w) q6)) (@Tropic.Op.eqSub q5 _ q6) q38
                                  have q40 := Tropic.Lin.ofGood _ _ _ (c w) _ _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q39)
                                  have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q40
                                  have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q36 _ q41
                                  have q44 := And.left (@And.right _ _ (@And.right _ _ (@spec w)))
                                  have q50 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                  have q52 := fun (q1 : ¬AlmostEq (Scale.v g) q2 (c w)) => have q19 := (fun (q18 : ¬Tropic.Cmp q5 (Scale.v g) q6 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q19) q22 :); have q25 := (fun (q9 : ¬Tropic.Cmp q5 q10 q11 q8) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 2 q8 15 rfl rfl) q9 :);
                                    have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q15) (Tropic.Pack.spot (Nat.pow 15 2)) q16 :); (Tropic.Lin.finish q5 q12 false q11 true (Tropic.Pack.spot (Nat.pow 15 3))
                                    (@Tropic.spot_intro q5 _ 3 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 2))) q17 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) q23 :) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q25) q23 :); have q28 := (fun (q7 : ¬Tropic.Cmp q5 (Scale.v g) q6 q8) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 q8 15 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 _ 0 q6 15 rfl rfl) q7 q26 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ _ q6 _ (@Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) q11 _
                                    (Tropic.spot_intro q5 q12 3 q11 15 rfl rfl) (Classical.byContradiction q19) q22 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q10 q11 _ (Tropic.spot_intro q5 q12 3 q11 15 rfl rfl) q8 _
                                    (Tropic.spot_intro q5 q12 2 q8 15 rfl rfl) (Classical.byContradiction q25) q23 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q30 := (fun
                                    (q3 : Tropic.Cmp q5 (Scale.v g) (c w) q6) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q6 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g _) q3) (Classical.byContradiction q28) :);
                                    have q46 := (fun (q43 : Tropic.Good q5 true true (c w)) => Tropic.Step.cmp_z _ _ _ _ q30 (Tropic.Step.sign_zero q5 (c w) q44 q43) :); have q48 := (fun (q31 : ¬Tropic.Cmp q5 q10 (c w) q6) =>
                                    have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) q31 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (c w) _ q33) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 15 0))) q34 :); (Tropic.Lin.finish q5 q12 true (c w) true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q12 1 (c w) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))))
                                    (Tropic.Lin.plus _ _ _ _ _ q35 _ q42) 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) q46 :) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 (c w) 15 rfl rfl) _ _
                                    (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 (c w) 15 rfl rfl) q30 q22 _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                  exact Classical.byContradiction q52)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := fun (q1 : ¬Grow (Scale.v g) (Scale.R.val (f Pin.c)) 1) => q1 (@Scale.R.mod g (f Pin.c))
                                                                             exact Classical.byContradiction q2))

theorem res_avg {f : Pin → ℝˢ} (m : ∀ p, g.Mod (f p)) :
    g.res (w.avg f) = w.E (fun p => g.res (f p)) := by
  apply Scale.res_eq
  apply AlmostEq.trans _ (E_approx w _).symm
  (suffices q0 : ∀ (i : Pin), AlmostEq (Scale.v g) (f i) (Scale.R.val (Scale.res g (f i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Sums.self (Obj.El (fixed ℝ)) instFieldHy Pin (avg w) (instSummatorElFixedRealPinAvg w) (fun i => f i) True.intro
      have q2 := @Sums.self (Obj.El (fixed ℝ)) instFieldHy Pin (avg w) (instSummatorElFixedRealPinAvg w) (fun i => Scale.R.val (Scale.res g (f i))) True.intro
      exact @Sums.pointwise _ _ _ _ _ _ false (instAscendElFixedRealPinAvgAlmostEqFalse w (Scale.v g)) _ _ _ _ q1 q2 True.intro q0))
  exact fun p => Scale.res_approx (m p)

/-- Two-point distribution (zero on c); weight t on b. -/
def two (t : ℝˢ) (ht : 0 ≤ t ∧ t ≤ 1) : Weights :=
  make (1-t) t 0 (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := 1 - t
                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                      let q5 := Tropic.Op.sub q4 (q2 + t + 0) (Tropic.Step.one q4)
                      let q6 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => t) (Tropic.fork q4 2 (fun h => Tropic.Step.one q4) fun h => q2 + t)) (Tropic.fork q4 5
                        (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => q2 + t + 0) (Tropic.fork q4 6 (fun h => q5) fun h => Tropic.Op.sub q4 t (Tropic.Step.one q4))) }
                      have q7 := Tropic.spot_intro q4 q6 2 (Tropic.Step.one q4) 15 rfl rfl
                      have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q6 0 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q6 1 t 15 rfl rfl) _ _ q7 (Tropic.Op.subRow q4 (Tropic.Step.one q4) t)
                      have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q6 0 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q6 1 t 15 rfl rfl) _ _ (Tropic.spot_intro q4 q6 3 (q2 + t) 15 rfl rfl) rfl
                      have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                      have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q6 _ _ (Tropic.spot_intro q4 q6 3 (q2 + t) 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q6 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q6 5 _ 15 rfl rfl) rfl) _
                        (@Tropic.Lin.rzNeg q4 q6 _ (@Tropic.Lin.radd q4 q6 q5 _ (@Tropic.spot_intro q4 q6 6 q5 15 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q4 q6 5 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                      have q12 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                      have q13 := Tropic.spot_intro q4 q6 4 (Tropic.Step.zero q4) 15 rfl rfl
                      have q14 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ false q5 true _ _ q13 rfl)
                      have q17 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q4 q6 _ q8 _ (@Tropic.Lin.radd q4 q6 _ _ (@Tropic.spot_intro q4 q6 7 _ 15 rfl rfl) _ _ q7 t _ (Tropic.spot_intro q4 q6 1 t 15 rfl rfl)
                        (@Tropic.Op.subRow q4 t _)))
                      have q18 := Tropic.spot_intro q4 q6 7 (Tropic.Op.sub q4 t (Tropic.Step.one q4)) 15 rfl rfl
                      have q19 := @Iff.mp (t ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 t (Tropic.Step.one q4))) (Tropic.Op.leSub q4 t (Tropic.Step.one q4)) (And.right ht)
                      have q20 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q18 q19)
                      have q22 := fun (q16 : ¬Tropic.Good q4 true false q2) => Tropic.Lin.finish q4 q6 true q2 false (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q6 0 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) q20 0 (@Tropic.checked q4 q6 _ 15 rfl rfl) q16
                      have q23 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                      have q29 := fun (q1 : @Not (@And (0 ≤ q2) (@And (0 ≤ t) (@And (@LE.le (Obj.El (fixed ℝ)) _ 0 0) (q2 + t + 0 = 1))))) => have q27 := (fun (q15 : Tropic.Good q4 false false q5) => have q24 := (@Iff.mpr (q2 + t + 0 = 1)
                        (Tropic.Good q4 false false q5) (@Tropic.Op.eqSub q4 _ _) q15 :); have q25 := (@And.intro (@LE.le (Obj.El (fixed ℝ)) _ 0 0) _ (Tropic.Step.of_zero _ _ true q23) q24 :); have q26 := (@And.intro (0 ≤ q2) _
                        (Classical.byContradiction q22) (And.intro (And.left ht) q25) :); (q1 q26 :) :); (Tropic.Lin.finish q4 q6 false q5 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                                                            (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4)))
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                            (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) (Tropic.Pack.swap
                                                                                                            (Tropic.Pack.spot (Nat.pow 15 4)))) q14 0 (@Tropic.checked q4 q6 _ 15 rfl rfl) q27 :)
                      exact Classical.byContradiction q29))

theorem E_two (t : ℝˢ) (ht) (f : Pin → g.R) :
    (two t ht).E f = (1-g.res t)*f .a + g.res t * f .b := by
  simp [E,two,Scale.res_sub g.mod_one (show g.Mod t from by (set_option backward.isDefEq.respectTransparency false in
                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                             let q5 := Tropic.Step.one q4
                                                             have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                             have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => t) fun h => Tropic.Op.sub q4 t q5) }) 0 q5 7 rfl rfl
                                                             have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => t) fun h => Tropic.Op.sub q4 t q5) }) 2
                                                               (Tropic.Op.sub q4 t q5) 7 rfl rfl
                                                             have q11 := @Iff.mp (t ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 t q5)) (Tropic.Op.leSub q4 t q5) (And.right ht)
                                                             have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => t) fun h => Tropic.Op.sub q4 t q5) }) 1 t 7 rfl rfl
                                                             have q21 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => t) fun h => Tropic.Op.sub q4 t q5) }) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                             have q23 := fun (q1 : ¬Scale.Mod g t) => have q16 := (fun (q14 : Tropic.Good q4 true true t) => Tropic.Step.cmp_z q4 (Scale.v g) t q5 q1 (Tropic.Step.sign_zero q4 t
                                                               (And.left ht) q14) :); have q18 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) t q5) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ t _ _ _ q10 q11) :);
                                                               have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ t _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q5 _
                                                               (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) t _ (@Tropic.spot_intro q4 _ 1 t 7 rfl rfl) (@Tropic.Op.subRow q4 t q5))) _ q12 :); (Tropic.Lin.finish q4
                                                               ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => t) fun h => Tropic.Op.sub q4 t q5) }) true t true (Tropic.Pack.spot (Nat.pow 7 1))
                                                               (@Tropic.spot_intro q4 _ 1 t 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 7 2))))) q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q9 (Classical.byContradiction q18) (Tropic.Step.cmp_z q4
                                                               (Scale.v g) t q5 q1) (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q19 q1 q7 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                                             exact Classical.byContradiction q23))]

theorem avg_two (t : ℝˢ) (ht) (f : Pin → ℝˢ) :
    (two t ht).avg f = (1-t)*f .a + t * f .b := by
  simp [avg,avg3,two]

def unary := two 0 (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                        have q7 := fun (q5 : ¬Tropic.Good q3 true false (Tropic.Step.one q3)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q5)
                        have q8 := @And.intro (@LE.le (Obj.El (fixed ℝ)) _ 0 0) (@LE.le (Obj.El (fixed ℝ)) _ 0 1) (Tropic.Step.of_zero _ _ true q4) (Classical.byContradiction q7)
                        have q9 := fun (q1 : @Not (@And (@LE.le (Obj.El (fixed ℝ)) _ 0 0) (@LE.le (Obj.El (fixed ℝ)) _ 0 1))) => q1 q8
                        exact Classical.byContradiction q9))

theorem E_unary (f : Pin → g.R) : unary.E f = f .a := by simp [unary,E_two]
theorem avg_unary (f : Pin → ℝˢ) : unary.avg f = f .a := by simp [unary,avg_two]

end Weights
end OAI.NumberTheory.RankCircuits.Dynamo
