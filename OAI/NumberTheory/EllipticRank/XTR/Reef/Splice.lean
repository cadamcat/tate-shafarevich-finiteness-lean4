-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Surf

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

def splitSwap {A I : Type} (s : Finset A) :
    Equiv.Perm ((I → A → Bool) × (I → A → Bool)) := by
  classical
  let f (z : (I → A → Bool) × (I → A → Bool)) := ((fun r i => if i ∈ s then z.1 r i else z.2 r i),
    (fun r i => if i ∈ s then z.2 r i else z.1 r i))
  have g z : f (f z) = z := by ext <;> simp [f] <;> split <;> rfl
  exact ⟨f,f,g,g⟩


variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}


def splitter (s : HFinset A) : HPerm (Sea A ×ᵢ Sea A) := Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) × Finset (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Equiv.Perm (((Fin
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Fin (delta% (delta% (delta% ρ.1).1).2)) × Fin (delta% (delta% ρ.1).2) → (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Bool) × ((Fin
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Fin (delta% (delta% (delta% ρ.1).1).2)) × Fin (delta% (delta% ρ.1).2) → (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Bool))) (fun ρ => splitSwap (delta% ρ.2))
  (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => Finset (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (HFinset A) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty A) chunks) height) extent) s) (HPerm (ProdObj (Sea A) (Sea A))) (by
                                                             (set_option backward.isDefEq.respectTransparency false in
                                                              let q4 := GermKit.U.standard Type
                                                              let q37 := ProdObj (Sea A) (Sea A)
                                                              have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q48 := (fun (q5 : Reidx q1)
                                                                (q6 : (i : ShelfModel.Sample) → Finset (q2 (q5.run i))) (q7 : Rep q5.stage s q6) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i))
                                                                (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q46 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q5.stage chunks q8) =>
                                                                have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q8 q14 q9 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q8
                                                                (@Transfer.Prog.models_empty q5.stage) q9 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Type) q4 _ Current.Piece _ (fun i => Fin (q8 i)) (@Transfer.Prog.models_empty q5.stage) q20 :); have q44 := (fun (q10 : ShelfModel.Sample → ℕ)
                                                                (q11 : Rep q5.stage height q10) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q10 q15 q11 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                ℕ) (fixed ℕ) _ height _ q10 (@Transfer.Prog.models_empty q5.stage) q11 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :);
                                                                have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q10 i)) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q8 i) × Fin (q10 i)) (@Transfer.Prog.models_empty q5.stage) q25 :);
                                                                have q42 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q5.stage extent q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q12 q16 q13 :);
                                                                have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.1.2) (HFinset A) _ s _ q6 q17 q7 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                (fixed ℕ) _ extent _ q12 (@Transfer.Prog.models_empty q5.stage) q13 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :);
                                                                have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q12 i)) q26 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q8 i) × Fin (q10 i)) × Fin (q12 i))
                                                                (@Transfer.Prog.models_empty q5.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet A) _ (fun i => q2 (q5.run i) → Bool) q31
                                                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q14 (@Transfer.tr_std _ Type Bool))) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Sea A) _ (fun i => (Fin (q8 i) × Fin (q10 i)) × Fin (q12 i) → q2 (q5.run i) → Bool)
                                                                (@Transfer.Prog.models_empty q5.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Sea A) _ (fun i => (Fin (q8 i) × Fin (q10 i)) × Fin (q12 i) → q2
                                                                (q5.run i) → Bool) q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _
                                                                (fun i => ((Fin (q8 i) × Fin (q10 i)) × Fin (q12 i) → q2 (q5.run i) → Bool) × ((Fin (q8 i) × Fin (q10 i)) × Fin (q12 i) → q2 (q5.run i) → Bool))
                                                                (@Transfer.Prog.models_empty q5.stage) q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => ((Fin (q8 i) × Fin (q10 i)) × Fin (q12 i) → q2
                                                                (q5.run i) → Bool) × ((Fin (q8 i) × Fin (q10 i)) × Fin (q12 i) → q2 (q5.run i) → Bool)) q38 q36 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q39 :);
                                                                have q41 := (@Transfer.Prog.fits q5.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) × Finset ρ.1.1.1.2) (fun ρ => Equiv.Perm
                                                                (((Fin ρ.1.1.1.2 × Fin ρ.1.1.2) × Fin ρ.1.2 → ρ.1.1.1.1.2 → Bool) × ((Fin ρ.1.1.1.2 × Fin ρ.1.1.2) × Fin ρ.1.2 → ρ.1.1.1.1.2 → Bool))) (fun ρ => splitSwap ρ.2)
                                                                (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => Finset ρ.1.1.1.2) (HFinset A) (Transfer.Prog.push
                                                                ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                                ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) chunks) height) extent) s) (HPerm q37) (fun i =>
                                                                ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run i)⟩, q8 i⟩, q10 i⟩, q12 i⟩, q6 i⟩) q18 q40 :); (Transfer.doneBase q5.stage _ q41 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                (@Transfer.tr_std q5.stage Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                (@Transfer.tr_std q5.stage Type ℕ) q46 :) :); (Transfer.discharge _ _ (HFinset A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                (PUnit.{1}) _ q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
                                                              exact Transfer.doneClose _ _ q52))
/-- Take pivot columns from y, rest from x. For labels off s,
can couple with pivot by splicing. -/
def splice (s) (y x : Sea A) := ifst (splitter s (ipair y x))

theorem diagonal (s : HFinset A) (F : Sea A → Sea A → G.R)
    (h : ∀ y x, F y x = F (splice s y x) (splice s y x))
    (l : Legal F) :
    ravg (fun y => ravg fun x => F y x) = ravg fun x => F x x := by
  have d := ravg_expand (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                                    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) J) ‹Plot x›))) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) J) ‹Plot x›))) (splitter s) (fun z => F (ifst z) (ifst z))
  rw [ravg_pair (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                            (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) J) ‹Plot x›))) _] at d; simp at d; rw [d]
  (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), @Eq (Scale.R G) (ravg fun x => F i x) (@ravg G (Sea A) instHFiniteOfTestable _ (fun j => F (ifst (HEquiv.eval (splitter s) (ipair i j))) (ifst (HEquiv.eval (splitter s) (ipair i j))))) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q4 := internalSpace Dyn
      have q7 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
      have q8 := @Scale.instSmallProdObj _ _ _ q7 instSmallRootSheet
      have q9 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
      have q10 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q9)
      have q11 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q8 q10)
      have q14 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
      have q15 := @instHFiniteProdObj _ _ q14 (instHFiniteHFin extent)
      have q16 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
      have q17 := @instHFiniteOfTestable _ (@instTestableOfAir _ q16)
      have q18 := @instHFiniteArr _ _ q17 (@instHFiniteFixedOfFinite _ Bool.instFinite)
      let q31 := Space.witness q4
      have q33 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Sea A) q1 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => q11) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => q11)) :); have q19 := (fun (q13 : NSA.Obj.El q1.obj) => @instHFiniteArr _ _ q15 q18 :);
        have q20 := (@Plot.app _ _ _ _ _ _ _ _ q12 q19 (plot_proof q19) :); have q22 := (fun (q21 : NSA.Obj.El q1.obj) => @tape_nonempty A Reed :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 q22 (plot_proof q22) :); have q30 := (fun
        (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q1.obj)) (q26 : NSA.Obj.El q24.obj → NSA.Obj.El (Sea A)) (q27 : Plot q26) => have q28 := (Plot.app (@legal_ieval_const q24.obj q1.obj q25 q24) (plot_id q24) :); have q29 := (Plot.app
        (l q24) (Plot.app (Plot.asLegal q3 q24) q28) :); (Plot.app q29 q27 :) :); have q32 := (@plot_fun q1 (fun i => NSA.Obj.El (Sea A)) (fun i x => Scale.R G) q4 q31 (fun i => instLawElInternalSpaceDyn (Sea A)) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => F (q2 i) x) q30 :); (Plot.app q23 q32 :)
      have q34 := @instHFiniteArr _ _ q15 q18
      have q35 := @tape_nonempty A Reed
      have q36 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q31 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun x => F i x) q33
      let q37 := HDist.measure (HDist.unif (Sea A))
      have q38 := @HMeasure.slim_of_testable _ q37 q11
      have q39 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
      have q40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q37) (fun i => ravg fun x => F i x) q36
      let q59 := ProdObj (Sea A) (Sea A)
      have q62 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q67 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      have q81 := fun (q41 : Probe) (q42 : NSA.Obj.El q41.obj → NSA.Obj.El (Sea A)) (q43 : Plot q42) => have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Sea A) q41 :); have q46 := (plot_proof (fun
        (q45 : NSA.Obj.El q41.obj) => q11) :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q41) q44) (fun (q45 : NSA.Obj.El q41.obj) => q11) q46 :); have q49 := (fun (q48 : NSA.Obj.El q41.obj) =>
        @instHFiniteOfTestable _ q11 :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q47 q49 (plot_proof q49) :); have q52 := (plot_proof (fun (q51 : NSA.Obj.El q41.obj) => q35) :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ q50 (fun
        (q51 : NSA.Obj.El q41.obj) => q35) q52 :); have q79 := (fun (q54 : Probe) (q55 : NSA.Obj.El (Arr q54.obj q41.obj)) (q56 : NSA.Obj.El q54.obj → NSA.Obj.El (Sea A)) (q57 : Plot q56) => have q61 := (fun (q58 : NSA.Obj.El q54.obj) =>
        @ifst._proof_1 (Sea A) (Sea A) (HEquiv.eval (splitter s) (ipair (q42 (ieval q55 q58)) (q56 q58))) :); have q63 := (@legal_auto _ _ _ q62 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) q54 :); have q66 := (fun (q64 : NSA.Obj.El q54.obj) => @HEquiv.eval._proof_1 q59 q59 (splitter s) (ipair (q42
        (ieval q55 q64)) (q56 q64)) :); have q68 := (@legal_auto _ _ _ q67 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q59 q59) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q59) q59) (splitter s)) q54 :); have q71 := (fun (q69 : NSA.Obj.El q54.obj) => @ipair._proof_1 (Sea A) (Sea A)
        (q42 (ieval q55 q69)) (q56 q69) :); have q72 := (Plot.app (@legal_ieval_const q54.obj q41.obj q55 q54) (plot_id q54) :); have q73 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q63 (Plot.app (Plot.asLegal q43 q54) q72) :);
        have q74 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q73 q57 :); have q75 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => ipair (q42 (ieval q55 i)) (q56 i)) q68 (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q74) :);
        have q76 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => HEquiv.eval (splitter s) (ipair (q42 (ieval q55 i)) (q56 i))) q63 (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q75) :);
        have q77 := (@Plot.app _ _ _ _ _ _ _ _ (l q54) (fun i => ifst (HEquiv.eval (splitter s) (ipair (q42 (ieval q55 i)) (q56 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q76) :); (@Plot.app _ _ _ _ _ _ _ _ q77 (fun i => ifst
        (HEquiv.eval (splitter s) (ipair (q42 (ieval q55 i)) (q56 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q76) :) :); have q80 := (@plot_fun q41 (fun i => NSA.Obj.El (Sea A)) (fun i x => Scale.R G) q4 q31 (fun i =>
        instLawElInternalSpaceDyn (Sea A)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => F (ifst (HEquiv.eval (splitter s) (ipair (q42 i) j))) (ifst (HEquiv.eval (splitter s) (ipair (q42 i) j)))) q79 :);
        (Plot.app q53 q80 :)
      have q82 := @instHFiniteOfTestable _ q11
      have q83 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q31 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => F (ifst (HEquiv.eval (splitter s) (ipair i j)))
        (ifst (HEquiv.eval (splitter s) (ipair i j)))) q81
      have q84 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q37) (fun i => ravg fun j => F (ifst (HEquiv.eval (splitter s) (ipair i j))) (ifst (HEquiv.eval (splitter s) (ipair i j)))) q83
      have q85 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q38 q39 _ (@instSupportSupp (Sea A) q37)
      have q86 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q40 q84 True.intro q0)); intro; 
                    (suffices q0 : (by rename_i qi1 qi2; exact (∀ (i : NSA.Obj.El (Sea A)), F qi2 i = F (ifst (HEquiv.eval (splitter s) (ipair qi2 i))) (ifst (HEquiv.eval (splitter s) (ipair qi2 i)))) : Prop) from (by
                        rename_i qi1 qi2
                        set_option backward.isDefEq.respectTransparency false in
                        have q5 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Sea A)) qi2 q1 :); (Plot.app (Plot.app (l q1) q4) q3 :)
                        have q6 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                          F qi2 i) q5
                        have q7 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                        have q8 := @instHFiniteProdObj _ _ q7 (instHFiniteHFin extent)
                        have q9 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                        have q10 := @instHFiniteOfTestable _ (@instTestableOfAir _ q9)
                        have q11 := @instHFiniteArr _ _ q10 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                        have q12 := @instHFiniteArr _ _ q8 q11
                        have q13 := @tape_nonempty A Reed
                        let q14 := HDist.measure (HDist.unif (Sea A))
                        have q15 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                        have q16 := @Scale.instSmallProdObj _ _ _ q15 instSmallRootSheet
                        have q17 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                        have q18 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q17)
                        have q19 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q16 q18)
                        have q20 := @HMeasure.slim_of_testable _ q14 q19
                        have q21 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                        have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q14) (fun i => F qi2 i) q6
                        let q27 := ProdObj (Sea A) (Sea A)
                        have q30 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                        let q31 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)
                        have q35 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                        have q39 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
                        have q46 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El (Sea A)) (q25 : Plot q24) => have q29 := (fun (q26 : NSA.Obj.El q23.obj) => @ifst._proof_1 (Sea A) (Sea A) (HEquiv.eval (splitter s) (ipair qi2
                          (q24 q26))) :); have q34 := (fun (q32 : NSA.Obj.El q23.obj) => @HEquiv.eval._proof_1 q27 q27 (splitter s) (ipair qi2 (q24 q32)) :); have q36 := (@legal_auto _ _ _ q35 (Transfer.Prog.push
                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q27 q27) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                          (GermKit.U.standard Type) Transfer.Prog.empty q27) q27) (splitter s)) q23 :); have q38 := (fun (q37 : NSA.Obj.El q23.obj) => @ipair._proof_1 (Sea A) (Sea A) qi2 (q24 q37) :); have q40 := (@legal_auto _ _ _ q39
                          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Sea A) q31 qi2) q23 :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q40 q25 :); have q42 := (@Transfer.Prog.plot_push _ _
                          (fun ρ => ρ.1.1.2) _ _ (fun i => ipair qi2 (q24 i)) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q41) :); have q43 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => HEquiv.eval (splitter s)
                          (ipair qi2 (q24 i))) (@legal_auto _ _ _ q30 q31 q23) (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q42) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ (l q23) (fun i => ifst (HEquiv.eval (splitter s) (ipair qi2 (q24 i))))
                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q43) :); (@Plot.app _ _ _ _ _ _ _ _ q44 (fun i => ifst (HEquiv.eval (splitter s) (ipair qi2 (q24 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q43) :)
                        have q47 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                          (fun i => F (ifst (HEquiv.eval (splitter s) (ipair qi2 i))) (ifst (HEquiv.eval (splitter s) (ipair qi2 i)))) q46
                        have q48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q14) (fun i => F (ifst (HEquiv.eval (splitter s) (ipair qi2 i))) (ifst (HEquiv.eval (splitter s)
                          (ipair qi2 i)))) q47
                        have q49 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportSupp (Sea A) q14)
                        have q50 := @Scale.instIsStrictOrderedRingR G
                        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q22 q48 True.intro q0)); exact h _

def Off (s a : HFinset A) := ∀ i, i ∈ a → i ∉ s

theorem Surf.splice_on (h : Surf T f X m) (s y x) :
    X s (splice s y x) = X s y := by
  apply h.reads; intro r i u; (suffices q0 : ∀ {A : Type} (s : Finset A), ∀ i ∈ s, ∀ (capture capture_1 capture_2 : ℕ) (y x : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool)
                                 (r : (Fin capture × Fin capture_1) × Fin capture_2), (DFunLike.coe
                                 (F := ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) × ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) ≃ ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) × ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool))
                                 (β := fun (x : ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) × ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool)) =>
                                 ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) × ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool)) (splitSwap s) (y, x)).1 r i = y r i from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q4 := GermKit.U.standard Type
                                  let q75 := ieval (splice s y x) r
                                  let q86 := ProdObj (Sea A) (Sea A)
                                  have q87 := @ifst._proof_1 (Sea A) (Sea A) (HEquiv.eval (splitter s) (ipair y x))
                                  have q88 := @HEquiv.eval._proof_1 q86 q86 (splitter s) (ipair y x)
                                  have q144 := fun (q95 : ShelfModel.Stage) => have q142 := (fun (q96 : ShelfModel.Sample → Type) (q97 : Rep q95 A q96) => have q140 := (fun (q98 : Reidx q95) (q99 : (i : ShelfModel.Sample) → Finset (q96
                                    (q98.run i))) (q100 : Rep q98.stage s q99) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q96 (q98.run i)) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx q97 q98) :);
                                    have q138 := (fun (q101 : ShelfModel.Sample → ℕ) (q102 : Rep q98.stage chunks q101) => have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q101 q107 q102 :);
                                    have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q101 (@Transfer.Prog.models_empty q98.stage) q102 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q112 :);
                                    have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q101 i)) (@Transfer.Prog.models_empty q98.stage) q113 :); have q136 := (fun (q103 : ShelfModel.Sample → ℕ)
                                    (q104 : Rep q98.stage height q103) => have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q103 q108 q104 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                    (fixed ℕ) _ height _ q103 (@Transfer.Prog.models_empty q98.stage) q104 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ Depth _ (fun i => Fin (q103 i)) q114 q116 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _
                                    (fun i => Fin (q101 i) × Fin (q103 i)) (@Transfer.Prog.models_empty q98.stage) q118 :); have q134 := (fun (q105 : ShelfModel.Sample → ℕ) (q106 : Rep q98.stage extent q105) =>
                                    have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q105 q109 q106 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.1.2) (HFinset A) _ s _ q99 q110 q100 :);
                                    have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q105 (@Transfer.Prog.models_empty q98.stage) q106 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q120 :);
                                    have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q105 i)) q119 q121 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q122 :);
                                    have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q101 i) × Fin (q103 i)) × Fin (q105 i)) (@Transfer.Prog.models_empty q98.stage) q123 :);
                                    have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet A) _ (fun i => q96 (q98.run i) → Bool) q124 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q107
                                    (@Transfer.tr_std _ Type Bool))) :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Sea A) _ (fun i => (Fin
                                    (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96 (q98.run i) → Bool) (@Transfer.Prog.models_empty q98.stage) q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Sea A) _ (fun i => (Fin
                                    (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96 (q98.run i) → Bool) q127 q126 :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q128 :); have q130 := (Transfer.Prog.models_push _
                                    (fun ρ => Type) q4 _ q86 _ (fun i => ((Fin (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96 (q98.run i) → Bool) × ((Fin (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96 (q98.run i) → Bool))
                                    (@Transfer.Prog.models_empty q98.stage) q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q86 _ (fun i => ((Fin (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96
                                    (q98.run i) → Bool) × ((Fin (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96 (q98.run i) → Bool)) q130 q129 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q131 :);
                                    have q133 := (@Transfer.Prog.fits q98.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) × Finset ρ.1.1.1.2) (fun ρ => Equiv.Perm
                                    (((Fin ρ.1.1.1.2 × Fin ρ.1.1.2) × Fin ρ.1.2 → ρ.1.1.1.1.2 → Bool) × ((Fin ρ.1.1.1.2 × Fin ρ.1.1.2) × Fin ρ.1.2 → ρ.1.1.1.1.2 → Bool))) (fun ρ => splitSwap ρ.2) (Transfer.Prog.push
                                    ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => Finset ρ.1.1.1.2) (HFinset A) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                    Type) q4 Transfer.Prog.empty A) chunks) height) extent) s) (HPerm q86) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q96 (q98.run i)⟩, q101 i⟩, q103 i⟩, q105 i⟩, q99 i⟩) q111 q132 :);
                                    (Transfer.doneBase q98.stage _ q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98.stage Type ℕ) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q98.stage Type ℕ) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98.stage Type ℕ) q138 :) :); (Transfer.discharge _ _ (HFinset A) _ _
                                    (@Transfer.Prog.rep_readType q95 _ _ _ _ (@Transfer.Prog.models_push q95 (PUnit.{1}) _ q4 _ A _ q96 (@Transfer.Prog.models_empty q95) q97)) q140 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 (Type 1) Type) q142 :)
                                  have q195 := fun (q1 : ShelfModel.Stage) => have q193 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q191 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2 (q5.run i)))
                                    (q7 : Rep q5.stage s q6) => have q189 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run i))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ A _ (fun i => q2 (q5.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                    (HFinset A) _ s _ (fun i => q6 (q8.run i)) q11 (Rep.reidx q7 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ i _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                    ρ.2 ∈ ρ.1.2) _ _ q13 :); have q188 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), q9 (q15.run i) ∈ q6 (q8.run (q15.run i))) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ A _ (fun i => q2 (q5.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ Bit _ (fun i => Bool) q36 (@Transfer.tr_std q15.stage Type Bool) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q186 := (fun (q17 : ShelfModel.Sample → ℕ)
                                    (q18 : Rep q15.stage chunks q17) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q17 (@Transfer.Prog.models_empty q15.stage) q18 :); have q24 := (Transfer.Prog.rep_readType _
                                    (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q17 i)) (@Transfer.Prog.models_empty q15.stage) q24 :); have q184 := (fun
                                    (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q15.stage height q19) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q19 (@Transfer.Prog.models_empty q15.stage) q20 :);
                                    have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q19 i)) q25 q27 :);
                                    have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q17 i) × Fin (q19 i))
                                    (@Transfer.Prog.models_empty q15.stage) q29 :); have q182 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q15.stage extent q21) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                    (fixed ℕ) _ extent _ q21 (@Transfer.Prog.models_empty q15.stage) q22 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ Sheet _ (fun i => Fin (q21 i)) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _
                                    (fun i => (Fin (q17 i) × Fin (q19 i)) × Fin (q21 i)) (@Transfer.Prog.models_empty q15.stage) q34 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet A) _ (fun i => q2 (q5.run (q8.run
                                    (q15.run i))) → Bool) q35 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q181 := (fun (q41 : Reidx q15.stage) (q42 : (i : ShelfModel.Sample) → (Fin (q17
                                    (q41.run i)) × Fin (q19 (q41.run i))) × Fin (q21 (q41.run i)) → q2 (q5.run (q8.run (q15.run (q41.run i)))) → Bool) (q43 : Rep q41.stage y q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ Current.Piece _ (fun i => Fin (q17 (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                    (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ _ q17 q18 q41))) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q19 (q41.run i))) q44
                                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ _ q19 q20 q41))) :);
                                    have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q17 (q41.run i)) × Fin (q19 (q41.run i)))
                                    (@Transfer.Prog.models_empty q41.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q21 (q41.run i))) q47 (@Transfer.Prog.rep_readType _ _ _ _ _
                                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ _ q21 q22 q41))) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    ρ.1.2 × ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q17 (q41.run i)) × Fin (q19 (q41.run i))) × Fin (q21 (q41.run i)))
                                    (@Transfer.Prog.models_empty q41.stage) q49 :); have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q41 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i =>
                                    q2 (q5.run (q8.run (q15.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q52
                                    (@Transfer.tr_std q41.stage Type Bool) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet A) _ (fun i =>
                                    q2 (q5.run (q8.run (q15.run (q41.run i)))) → Bool) q50 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q180 := (fun (q57 : Reidx q41.stage)
                                    (q58 : (i : ShelfModel.Sample) → (Fin (q17 (q41.run (q57.run i))) × Fin (q19 (q41.run (q57.run i)))) × Fin (q21 (q41.run (q57.run i))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run i))))) → Bool)
                                    (q59 : Rep q57.stage x q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q17 (q41.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx
                                    (Rep.reidx q18 q41) q57) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q17
                                    (q41.run (q57.run i)))) (@Transfer.Prog.models_empty q57.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q19 (q41.run (q57.run i)))
                                    (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q20 q41) q57) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ Depth _ (fun i => Fin (q19 (q41.run (q57.run i)))) q62 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ Row _ (fun i => Fin (q17 (q41.run (q57.run i))) × Fin (q19 (q41.run (q57.run i)))) (@Transfer.Prog.models_empty q57.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                    (fixed ℕ) _ extent _ (fun i => q21 (q41.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q22 q41) q57) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    Fin ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q21 (q41.run (q57.run i)))) q67 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    ρ.1.2 × ρ.2) _ _ q70 :); have q179 := (fun (q72 : Reidx q57.stage) (q73 : (i : ShelfModel.Sample) → (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21
                                    (q41.run (q57.run (q72.run i))))) (q74 : Rep q72.stage r q73) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))))
                                    (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q51 q57) q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q76
                                    (@Transfer.tr_std q72.stage Type Bool) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q17 (q41.run (q57.run (q72.run i)))))
                                    (@Transfer.Prog.models_empty q72.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ _ _ _ _
                                    (Rep.reidx (Rep.reidx q18 q41) q57) q72))) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q19 (q41.run (q57.run (q72.run i))))) q78
                                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q20 q41) q57) q72))) :);
                                    have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin
                                    (q19 (q41.run (q57.run (q72.run i))))) (@Transfer.Prog.models_empty q72.stage) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q21 (q41.run (q57.run
                                    (q72.run i))))) q81 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                    (Rep.reidx q22 q41) q57) q72))) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q17
                                    (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i))))) (@Transfer.Prog.models_empty q72.stage) q83 :);
                                    have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet A) _ (fun i => q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) q84
                                    (@Transfer.Prog.rep_readType _ _ _ _ _ q77) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Sea A) _ (fun i => (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run
                                    (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) (@Transfer.Prog.models_empty q72.stage)
                                    (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Sea A) _
                                    (fun i => (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run
                                    (q72.run i)))))) → Bool) q89 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q86 _ (fun i => ((Fin (q17
                                    (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) × ((Fin
                                    (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool))
                                    (@Transfer.Prog.models_empty q72.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q86 _ (fun i => ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run
                                    (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) × ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run
                                    (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool)) q93 q92 :); have q145 := (Rep.reidx (Rep.reidx
                                    (Rep.reidx q22 q41) q57) q72 :); have q146 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q41) q57) q72 :); have q147 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q41) q57) q72 :);
                                    have q148 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q17 (q41.run (q57.run (q72.run i)))) q76 q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                    (fixed ℕ) _ height _ (fun i => q19 (q41.run (q57.run (q72.run i)))) q148 q146 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q21 (q41.run (q57.run
                                    (q72.run i)))) q149 q145 :); have q151 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx q7 q8) q15) q41) q57) q72 :); have q152 := (Transfer.Prog.models_push _
                                    (fun ρ => Finset ρ.1.1.1.2) (HFinset A) _ s _ (fun i => q6 (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) q150 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (Transfer.doneClose _ _ q144) _ q152 :); have q154 := (@Transfer.Prog.models_push q72.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q86 q86) (Transfer.Prog.push
                                    ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q86) q86) (splitter s) (fun i => ⟨⟨PUnit.unit, ((Fin (q17 (q41.run (q57.run
                                    (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) × ((Fin (q17 (q41.run
                                    (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool)⟩, ((Fin (q17
                                    (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) × ((Fin
                                    (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool)⟩)
                                    (fun i => splitSwap (q6 (q8.run (q15.run (q41.run (q57.run (q72.run i))))))) q94 q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Sea A) _ y _ (fun i => q42 (q57.run (q72.run i))) q91
                                    (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q42 q43 q57) q72) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Sea A) _ x _ (fun i => q58 (q72.run i)) q155 (Rep.reidx q59 q72) :);
                                    have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (Sea A) (Sea A) y x) _ q156 :); have q158 := (@Transfer.Prog.models_push q72.stage
                                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q86 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q86 q86) (Transfer.Prog.push
                                    ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q86) q86) (splitter s)) (ipair y x) (fun i => ⟨⟨⟨PUnit.unit, ((Fin (q17 (q41.run (q57.run
                                    (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) × ((Fin (q17 (q41.run
                                    (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool)⟩, ((Fin (q17
                                    (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) × ((Fin
                                    (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run
                                    (q72.run i)))))) → Bool)⟩, splitSwap (q6 (q8.run (q15.run (q41.run (q57.run (q72.run i))))))⟩) (fun i => (q42 (q57.run (q72.run i)), q58 (q72.run i))) q154 q157 :);
                                    have q159 := (@Transfer.Prog.models_push q72.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q86 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Sea A)) (Sea A)) (HEquiv.eval (splitter s) (ipair y x)) (fun i => ⟨⟨PUnit.unit, (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19
                                    (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool⟩, (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin
                                    (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool⟩) (fun i => DFunLike.coe (splitSwap (q6 (q8.run
                                    (q15.run (q41.run (q57.run (q72.run i))))))) (q42 (q57.run (q72.run i)), q58 (q72.run i))) q91 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q158) :); have q160 := (@Transfer.Prog.models_push q72.stage
                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Reed (Packet A)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                    Type) q4 Transfer.Prog.empty Reed) (Packet A)) (splice s y x) (fun i => ⟨⟨PUnit.unit, (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run
                                    (q72.run i))))⟩, q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool⟩) (fun i => (DFunLike.coe (splitSwap (q6 (q8.run (q15.run (q41.run (q57.run (q72.run i))))))) (q42 (q57.run
                                    (q72.run i)), q58 (q72.run i))).1) q85 (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q159) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Reed _ r _ q73 q160 q74 :);
                                    have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Reed (Packet A) (splice s y x) r) _ q161 :); have q163 := (@Transfer.Prog.models_push q72.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                    (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) Bit) q75 (fun i =>
                                    ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i))))))⟩, Bool⟩) (fun i => (DFunLike.coe (splitSwap (q6 (q8.run (q15.run (q41.run (q57.run (q72.run i))))))) (q42 (q57.run
                                    (q72.run i)), q58 (q72.run i))).1 (q73 i)) q77 q162 :); have q164 := (Rep.reidx (@Rep.reidx _ A _ i _ (@Rep.reidx _ A _ i _ (@Rep.reidx _ A _ i q9 q10 q15) q41) q57) q72 :);
                                    have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ i _ (fun i => q9 (q15.run (q41.run (q57.run (q72.run i))))) q163 q164 :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (@ieval._proof_1 A Bit q75 i) _ q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Reed (Packet A)) _ y _ (fun i => q42 (q57.run (q72.run i))) q85 (@Rep.reidx _ _ _ y _
                                    (@Rep.reidx _ _ _ y q42 q43 q57) q72) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Reed _ r _ q73 q167 q74 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Reed
                                    (Packet A) y r) _ q168 :); have q170 := (@Transfer.Prog.models_push q72.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                    (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) Bit) (ieval y r) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i))))))⟩, Bool⟩)
                                    (fun i => q42 (q57.run (q72.run i)) (q73 i)) q77 q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ i _ (fun i => q9 (q15.run (q41.run (q57.run (q72.run i))))) q170 q164 :);
                                    have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit (ieval y r) i) _ q171 :); have q173 := (Transfer.tr_eq _ _ (ieval q75 i) (ieval (ieval y r) i) _ _ q166 q172 :);
                                    have q177 : (∀ (q174 : ShelfModel.Sample), (DFunLike.coe (splitSwap (q6 (q8.run (q15.run (q41.run (q57.run (q72.run q174))))))) (q42 (q57.run (q72.run q174)), q58 (q72.run q174))).1 (q73 q174) (q9
                                      (q15.run (q41.run (q57.run (q72.run q174))))) = q42 (q57.run (q72.run q174)) (q73 q174) (q9 (q15.run (q41.run (q57.run (q72.run q174)))))) := (fun (q174 : ShelfModel.Sample) => let q175 := (q41.run
                                    (q57.run (q72.run q174)) :); (q0 _ _ (q16 q175) (q17 q175) (q19 q175) (q21 q175) (q42 (q57.run (q72.run q174))) (q58 (q72.run q174)) (q73 q174) :) :); (Transfer.doneBase q72.stage _
                                    (Transfer.finish _ _ q173 q177) :) :); (Transfer.discharge _ _ Reed _ _ q71 q179 :) :); (Transfer.discharge _ _ (Sea A) _ _ q56 q180 :) :); (Transfer.discharge _ _ (Sea A) _ _ q40 q181 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q182 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q184 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q15.stage Type ℕ) q186 :) :); (Transfer.dischargeProof _ _ _ u _ q14 q188 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q189 :) :); (Transfer.discharge _ _ (HFinset A) _ _
                                    (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q191 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q193 :)
                                  exact Transfer.doneClose _ _ q195); rename_i qc0; clear A qc0 X f splice_on h s y x r i u; intro A s i u capture capture capture y x r); simp [splitSwap,u]

theorem Surf.splice_off (h : Surf T f X m) {s a} (u : Off s a) (y x) :
    X a (splice s y x) = X a x := by
  apply h.reads; intro r i v
  have b := u i v
  (suffices q0 : ∀ {A : Type} {s : Finset A}, ∀ i ∉ s, ∀ (capture capture_1 capture_2 : ℕ) (y x : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) (r : (Fin capture × Fin capture_1) × Fin capture_2), (DFunLike.coe
     (F := ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) × ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) ≃ ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) × ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool))
     (β := fun (x : ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) × ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool)) =>
     ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) × ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool)) (splitSwap s) (y, x)).1 r i = x r i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q75 := ieval (splice s y x) r
      let q86 := ProdObj (Sea A) (Sea A)
      have q87 := @ifst._proof_1 (Sea A) (Sea A) (HEquiv.eval (splitter s) (ipair y x))
      have q88 := @HEquiv.eval._proof_1 q86 q86 (splitter s) (ipair y x)
      have q144 := fun (q95 : ShelfModel.Stage) => have q142 := (fun (q96 : ShelfModel.Sample → Type) (q97 : Rep q95 A q96) => have q140 := (fun (q98 : Reidx q95) (q99 : (i : ShelfModel.Sample) → Finset (q96 (q98.run i)))
        (q100 : Rep q98.stage s q99) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q96 (q98.run i)) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx q97 q98) :); have q138 := (fun
        (q101 : ShelfModel.Sample → ℕ) (q102 : Rep q98.stage chunks q101) => have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q101 q107 q102 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ chunks _ q101 (@Transfer.Prog.models_empty q98.stage) q102 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _
        (fun i => Fin (q101 i)) (@Transfer.Prog.models_empty q98.stage) q113 :); have q136 := (fun (q103 : ShelfModel.Sample → ℕ) (q104 : Rep q98.stage height q103) => have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ height _ q103 q108 q104 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q103 (@Transfer.Prog.models_empty q98.stage) q104 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q103 i)) q114 q116 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q117 :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q101 i) × Fin (q103 i)) (@Transfer.Prog.models_empty q98.stage) q118 :); have q134 := (fun (q105 : ShelfModel.Sample → ℕ)
        (q106 : Rep q98.stage extent q105) => have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q105 q109 q106 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.1.2)
        (HFinset A) _ s _ q99 q110 q100 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q105 (@Transfer.Prog.models_empty q98.stage) q106 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q105 i)) q119 q121 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q122 :);
        have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q101 i) × Fin (q103 i)) × Fin (q105 i)) (@Transfer.Prog.models_empty q98.stage) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (Packet A) _ (fun i => q96 (q98.run i) → Bool) q124 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q107 (@Transfer.tr_std _ Type Bool))) :); have q126 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Sea A) _ (fun i => (Fin (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96 (q98.run i) → Bool)
        (@Transfer.Prog.models_empty q98.stage) q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Sea A) _ (fun i => (Fin (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96 (q98.run i) → Bool) q127 q126 :);
        have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q86 _ (fun i => ((Fin (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96
        (q98.run i) → Bool) × ((Fin (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96 (q98.run i) → Bool)) (@Transfer.Prog.models_empty q98.stage) q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q86 _ (fun i => ((Fin
        (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96 (q98.run i) → Bool) × ((Fin (q101 i) × Fin (q103 i)) × Fin (q105 i) → q96 (q98.run i) → Bool)) q130 q129 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q131 :); have q133 := (@Transfer.Prog.fits q98.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) × Finset ρ.1.1.1.2) (fun ρ => Equiv.Perm
        (((Fin ρ.1.1.1.2 × Fin ρ.1.1.2) × Fin ρ.1.2 → ρ.1.1.1.1.2 → Bool) × ((Fin ρ.1.1.1.2 × Fin ρ.1.1.2) × Fin ρ.1.2 → ρ.1.1.1.1.2 → Bool))) (fun ρ => splitSwap ρ.2) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => Finset ρ.1.1.1.2) (HFinset A) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) chunks) height) extent) s)
        (HPerm q86) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q96 (q98.run i)⟩, q101 i⟩, q103 i⟩, q105 i⟩, q99 i⟩) q111 q132 :); (Transfer.doneBase q98.stage _ q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98.stage Type ℕ) q134 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98.stage Type ℕ) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98.stage Type ℕ) q138 :) :); (Transfer.discharge _ _ (HFinset A) _ _
        (@Transfer.Prog.rep_readType q95 _ _ _ _ (@Transfer.Prog.models_push q95 (PUnit.{1}) _ q4 _ A _ q96 (@Transfer.Prog.models_empty q95) q97)) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 (Type 1) Type) q142 :)
      have q194 := fun (q1 : ShelfModel.Stage) => have q192 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q190 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2 (q5.run i))) (q7 : Rep q5.stage s q6) =>
        have q188 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run i))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q8.run i)))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset A) _ s _ (fun i => q6 (q8.run i)) q11 (Rep.reidx q7 q8) :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ i _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q13 :); have q186 := (fun (q15 : Reidx q8.stage)
        (q16 : ∀ (i : ShelfModel.Sample), q9 (q15.run i) ∉ q6 (q8.run (q15.run i))) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q36 (@Transfer.tr_std q15.stage Type Bool) :); have q38 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q184 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage chunks q17) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q17
        (@Transfer.Prog.models_empty q15.stage) q18 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q17 i))
        (@Transfer.Prog.models_empty q15.stage) q24 :); have q182 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q15.stage height q19) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q19
        (@Transfer.Prog.models_empty q15.stage) q20 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q19 i)) q25 q27 :);
        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q17 i) × Fin (q19 i)) (@Transfer.Prog.models_empty q15.stage) q29 :);
        have q180 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q15.stage extent q21) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q21 (@Transfer.Prog.models_empty q15.stage) q22 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q21 i)) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q17 i) × Fin (q19 i)) × Fin (q21 i)) (@Transfer.Prog.models_empty q15.stage) q34 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet A) _ (fun i => q2 (q5.run (q8.run (q15.run i))) → Bool) q35 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q179 := (fun
        (q41 : Reidx q15.stage) (q42 : (i : ShelfModel.Sample) → (Fin (q17 (q41.run i)) × Fin (q19 (q41.run i))) × Fin (q21 (q41.run i)) → q2 (q5.run (q8.run (q15.run (q41.run i)))) → Bool) (q43 : Rep q41.stage y q42) =>
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q17 (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ _ q17 q18 q41))) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q19 (q41.run i))) q44
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ _ q19 q20 q41))) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q17 (q41.run i)) × Fin (q19 (q41.run i))) (@Transfer.Prog.models_empty q41.stage) q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q21 (q41.run i))) q47 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ _ q21 q22 q41))) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _
        (fun i => (Fin (q17 (q41.run i)) × Fin (q19 (q41.run i))) × Fin (q21 (q41.run i))) (@Transfer.Prog.models_empty q41.stage) q49 :); have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q41 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q8.run (q15.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q52 (@Transfer.tr_std q41.stage Type Bool) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet A) _
        (fun i => q2 (q5.run (q8.run (q15.run (q41.run i)))) → Bool) q50 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q178 := (fun (q57 : Reidx q41.stage) (q58 : (i : ShelfModel.Sample) → (Fin
        (q17 (q41.run (q57.run i))) × Fin (q19 (q41.run (q57.run i)))) × Fin (q21 (q41.run (q57.run i))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run i))))) → Bool) (q59 : Rep q57.stage x q58) => have q60 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q17 (q41.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q18 q41) q57) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q17 (q41.run (q57.run i)))) (@Transfer.Prog.models_empty q57.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ height _ (fun i => q19 (q41.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q20 q41) q57) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q63 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q19 (q41.run (q57.run i)))) q62 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q17 (q41.run (q57.run i))) × Fin (q19 (q41.run (q57.run i)))) (@Transfer.Prog.models_empty q57.stage) q66 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q21 (q41.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q22 q41) q57) :);
        have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q21 (q41.run (q57.run i)))) q67 q69 :);
        have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q177 := (fun (q72 : Reidx q57.stage) (q73 : (i : ShelfModel.Sample) → (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run
        (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i))))) (q74 : Rep q72.stage r q73) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))))
        (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q51 q57) q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q76
        (@Transfer.tr_std q72.stage Type Bool) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q17 (q41.run (q57.run (q72.run i))))) (@Transfer.Prog.models_empty q72.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q18 q41) q57) q72))) :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q19 (q41.run (q57.run (q72.run i))))) q78 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q20 q41) q57) q72))) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ Row _ (fun i => Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) (@Transfer.Prog.models_empty q72.stage) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Sheet _ (fun i => Fin (q21 (q41.run (q57.run (q72.run i))))) q81 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q22 q41) q57) q72))) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q17 (q41.run (q57.run
        (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i))))) (@Transfer.Prog.models_empty q72.stage) q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet A) _
        (fun i => q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) q84 (@Transfer.Prog.rep_readType _ _ _ _ _ q77) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Sea A) _ (fun i => (Fin (q17
        (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool)
        (@Transfer.Prog.models_empty q72.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (Sea A) _ (fun i => (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run
        (q72.run i)))))) → Bool) q89 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q86 _ (fun i => ((Fin (q17 (q41.run (q57.run
        (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) × ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin
        (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool)) (@Transfer.Prog.models_empty q72.stage) q92 :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q86 _ (fun i => ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run
        (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) × ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run
        (q57.run (q72.run i)))))) → Bool)) q93 q92 :); have q145 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q41) q57) q72 :); have q146 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q41) q57) q72 :); have q147 := (Rep.reidx (Rep.reidx
        (Rep.reidx q18 q41) q57) q72 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q17 (q41.run (q57.run (q72.run i)))) q76 q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ height _ (fun i => q19 (q41.run (q57.run (q72.run i)))) q148 q146 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q21 (q41.run (q57.run (q72.run i)))) q149 q145 :);
        have q151 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx q7 q8) q15) q41) q57) q72 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.1.2) (HFinset A) _ s _ (fun i => q6
        (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) q150 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q144) _ q152 :); have q154 := (@Transfer.Prog.models_push q72.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q86 q86) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q86) q86)
        (splitter s) (fun i => ⟨⟨PUnit.unit, ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run
        (q72.run i)))))) → Bool) × ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run
        (q72.run i)))))) → Bool)⟩, ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run
        (q72.run i)))))) → Bool) × ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run
        (q72.run i)))))) → Bool)⟩) (fun i => splitSwap (q6 (q8.run (q15.run (q41.run (q57.run (q72.run i))))))) q94 q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Sea A) _ y _ (fun i => q42 (q57.run (q72.run i))) q91
        (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q42 q43 q57) q72) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Sea A) _ x _ (fun i => q58 (q72.run i)) q155 (Rep.reidx q59 q72) :);
        have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (Sea A) (Sea A) y x) _ q156 :); have q158 := (@Transfer.Prog.models_push q72.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q86
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q86 q86) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q86) q86) (splitter s)) (ipair y x) (fun i => ⟨⟨⟨PUnit.unit, ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2
        (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool) × ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run
        (q41.run (q57.run (q72.run i)))))) → Bool)⟩, ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run
        (q72.run i)))))) → Bool) × ((Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run
        (q72.run i)))))) → Bool)⟩, splitSwap (q6 (q8.run (q15.run (q41.run (q57.run (q72.run i))))))⟩) (fun i => (q42 (q57.run (q72.run i)), q58 (q72.run i))) q154 q157 :); have q159 := (@Transfer.Prog.models_push q72.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q86 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Sea A)) (Sea A)) (HEquiv.eval
        (splitter s) (ipair y x)) (fun i => ⟨⟨PUnit.unit, (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run
        (q72.run i)))))) → Bool⟩, (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21 (q41.run (q57.run (q72.run i)))) → q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool⟩)
        (fun i => DFunLike.coe (splitSwap (q6 (q8.run (q15.run (q41.run (q57.run (q72.run i))))))) (q42 (q57.run (q72.run i)), q58 (q72.run i))) q91 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q158) :);
        have q160 := (@Transfer.Prog.models_push q72.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Reed (Packet A)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Reed) (Packet A)) (splice s y x) (fun i => ⟨⟨PUnit.unit, (Fin (q17 (q41.run (q57.run (q72.run i)))) × Fin (q19 (q41.run (q57.run (q72.run i))))) × Fin (q21
        (q41.run (q57.run (q72.run i))))⟩, q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i)))))) → Bool⟩) (fun i => (DFunLike.coe (splitSwap (q6 (q8.run (q15.run (q41.run (q57.run (q72.run i))))))) (q42 (q57.run (q72.run i)), q58
        (q72.run i))).1) q85 (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q159) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Reed _ r _ q73 q160 q74 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Reed
        (Packet A) (splice s y x) r) _ q161 :); have q163 := (@Transfer.Prog.models_push q72.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) Bit) q75 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i))))))⟩, Bool⟩) (fun i => (DFunLike.coe (splitSwap (q6 (q8.run (q15.run
        (q41.run (q57.run (q72.run i))))))) (q42 (q57.run (q72.run i)), q58 (q72.run i))).1 (q73 i)) q77 q162 :); have q164 := (Rep.reidx (@Rep.reidx _ A _ i _ (@Rep.reidx _ A _ i _ (@Rep.reidx _ A _ i q9 q10 q15) q41) q57) q72 :);
        have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ i _ (fun i => q9 (q15.run (q41.run (q57.run (q72.run i))))) q163 q164 :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit q75 i) _ q165 :);
        have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Reed (Packet A) x r) _ (@Transfer.Prog.models_push _ _ _ _ _ r _ q73 (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q85 (Rep.reidx q59 q72)) q74) :);
        have q168 := (@Transfer.Prog.models_push q72.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty A) Bit) (ieval x r) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q41.run (q57.run (q72.run i))))))⟩, Bool⟩) (fun i => q58 (q72.run i) (q73 i)) q77 q167 :);
        have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ i _ (fun i => q9 (q15.run (q41.run (q57.run (q72.run i))))) q168 q164 :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit
        (ieval x r) i) _ q169 :); have q171 := (Transfer.tr_eq _ _ (ieval q75 i) (ieval (ieval x r) i) _ _ q166 q170 :);
        have q175 : (∀ (q172 : ShelfModel.Sample), (DFunLike.coe (splitSwap (q6 (q8.run (q15.run (q41.run (q57.run (q72.run q172))))))) (q42 (q57.run (q72.run q172)), q58 (q72.run q172))).1 (q73 q172) (q9 (q15.run (q41.run (q57.run
          (q72.run q172))))) = q58 (q72.run q172) (q73 q172) (q9 (q15.run (q41.run (q57.run (q72.run q172)))))) := (fun (q172 : ShelfModel.Sample) => let q173 := (q41.run (q57.run (q72.run q172)) :); (q0 _ (q16 q173) (q17 q173) (q19 q173)
        (q21 q173) (q42 (q57.run (q72.run q172))) (q58 (q72.run q172)) (q73 q172) :) :); (Transfer.doneBase q72.stage _ (Transfer.finish _ _ q171 q175) :) :); (Transfer.discharge _ _ Reed _ _ q71 q177 :) :); (Transfer.discharge _ _
        (Sea A) _ _ q56 q178 :) :); (Transfer.discharge _ _ (Sea A) _ _ q40 q179 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q180 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15.stage Type ℕ) q182 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q184 :) :); (Transfer.dischargeProof _ _ _ b _ (Transfer.tr_not _ _ q14) q186 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q188 :) :); (Transfer.discharge _ _ (HFinset A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ A _ q2
        (@Transfer.Prog.models_empty q1) q3)) q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q192 :)
      exact Transfer.doneClose _ _ q194); rename_i qc0; clear A qc0 X f splice_off h s a u y x r i v b; intro A s i b capture capture capture y x r); simp [splitSwap,b]
