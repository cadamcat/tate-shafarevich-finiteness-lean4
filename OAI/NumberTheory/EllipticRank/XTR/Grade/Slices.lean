-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Square
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Pack
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Stepwise descending cuts U j with U 0=⊤ and U n=⊥. -/
structure Slices (V : C.Obj) (n : ℕˢ) where
  U : ℕˢ → V.Sub
  desc (j) : U (j+1) ≤ U j
  start : U 0 = ⊤
  stop : U n = ⊥
  leg : Legal U

namespace Slices
variable {n : ℕˢ}

instance : Law (Slices V n) (internalSpace Dyn.{0} |>.hom C.zoneSpace) := Law.pull U
instance : AllLegal (Slices V n) := ⟨fun s => s.leg⟩
theorem legal_mk : Legal (@Slices.mk G κ C) := by
  (suffices q0 : ∀ (I : Probe) (X : NSA.Obj.El I.obj → HX.Obj C), Plot (α := fun (i : NSA.Obj.El I.obj) => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) X → ∀ (m : NSA.Obj.El I.obj → NSA.Obj.El
     (fixed ℕ)), Plot (α := fun (i : NSA.Obj.El I.obj) => NSA.Obj.El (fixed ℕ)) (S := internalSpace Dyn) m → ∀ (u : (i : NSA.Obj.El I.obj) → NSA.Obj.El (fixed ℕ) → Obj.Sub (X i)), Plot (α := fun (i : NSA.Obj.El I.obj) => NSA.Obj.El
     (fixed ℕ) → Obj.Sub (X i)) (S := Space.hom (internalSpace Dyn) C.zoneSpace) u → ∀ (d : ∀ (i : NSA.Obj.El I.obj) (j : NSA.Obj.El (fixed ℕ)), u i (j + OfNat.ofNat (nat_lit 1)) ≤ u i j), Plot (α := fun (i : NSA.Obj.El I.obj) =>
     ∀ (j : NSA.Obj.El (fixed ℕ)), u i (j + OfNat.ofNat (nat_lit 1)) ≤ u i j) (S := trivialSpace Unit) d → ∀ (a : ∀ (i : NSA.Obj.El I.obj), u i (OfNat.ofNat (nat_lit 0)) = ⊤), Plot (α := fun (i : NSA.Obj.El I.obj) => u i (OfNat.ofNat
     (nat_lit 0)) = ⊤) (S := trivialSpace Unit) a → ∀ (c : ∀ (i : NSA.Obj.El I.obj), u i (m i) = ⊥), Plot (α := fun (i : NSA.Obj.El I.obj) => u i (m i) = ⊥) (S := trivialSpace Unit) c → ∀ (t : ∀ (i : NSA.Obj.El I.obj), Legal (u i)), Plot
     (α := fun (i : NSA.Obj.El I.obj) => Legal (u i)) (S := trivialSpace Unit) t → Plot (α := fun (i : NSA.Obj.El I.obj) => Slices (X i) (m i)) (S := Space.hom (internalSpace Dyn) C.zoneSpace) fun (i : NSA.Obj.El I.obj) =>
     { U := u i, desc := d i, start := a i, stop := c i, leg := t i } from (by
      set_option backward.isDefEq.respectTransparency false in
      let q14 := Space.hom (internalSpace Dyn) C.zoneSpace
      let q19 := trivialSpace Unit
      let q55 := Space.hom q19 q14
      let q58 := Space.hom q19 q55
      let q61 := Space.hom q19 q58
      let q64 := Space.hom q19 q61
      let q67 := Space.hom q14 q64
      exact fun (q1 : Probe) => have q69 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q66 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj))
        (q8 : NSA.Obj.El q6.obj → NSA.Obj.El (fixed ℕ)) (q9 : Plot q8) => have q63 := (fun (q10 : Probe) (q11 : NSA.Obj.El (Arr q10.obj q6.obj)) (q12 : (j : NSA.Obj.El q10.obj) → NSA.Obj.El (fixed ℕ) → Obj.Sub (q4 (ieval q7 (ieval q11 j))))
        (q13 : Plot q12) => have q60 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q10.obj)) (q17 : ∀ (j : NSA.Obj.El q15.obj) (j_1 : NSA.Obj.El (fixed ℕ)), q12 (ieval q16 j) (j_1 + 1) ≤ q12 (ieval q16 j) j_1) (q18 : Plot q17) =>
        have q34 := (@Plot.reindex _ _ _ _ _ (@Plot.reindex _ _ _ _ _ q9 q10 q11) q15 q16 :); have q57 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q15.obj)) (q22 : ∀ (j : NSA.Obj.El q20.obj), q12 (ieval q16 (ieval q21 j)) 0 = ⊤)
        (q23 : Plot q22) => have q32 := (@Plot.reindex _ _ _ _ _ (@Plot.reindex q10 _ _ _ _ (@Plot.reindex q6 _ _ _ _ (@Plot.reindex q2 _ _ _ q4 q5 q6 q7) q10 q11) q15 q16) q20 q21 :); have q42 := (fun (q41 : NSA.Obj.El q20.obj) => q17
        (ieval q21 q41) :); have q54 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q20.obj)) (q26 : ∀ (j : NSA.Obj.El q24.obj), q12 (ieval q16 (ieval q21 (ieval q25 j))) (q8 (ieval q11 (ieval q16 (ieval q21 (ieval q25 j))))) = ⊥)
        (q27 : Plot q26) => have q35 := (@Plot.reindex _ _ _ _ _ (@Plot.reindex _ _ _ _ _ q34 q20 q21) q24 q25 :); have q40 := (fun (q39 : NSA.Obj.El q24.obj) => q17 (ieval q21 (ieval q25 q39)) :); have q43 := (@Plot.reindex _ _ _ _ q42
        (@Plot.reindex q15 _ q19 _ q17 q18 q20 q21) q24 q25 :); have q47 := (fun (q46 : NSA.Obj.El q24.obj) => q22 (ieval q25 q46) :); have q52 := (fun (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q24.obj))
        (q30 : ∀ (j : NSA.Obj.El q28.obj), Legal (q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 j)))))) (q31 : Plot q30) => have q33 := (@Plot.reindex _ _ _ _ _ (@Plot.reindex _ _ _ _ _ q32 q24 q25) q28 q29 :);
        have q36 := (@Plot.reindex _ _ _ _ _ (@Plot.reindex q20 _ q14 _ _ (@Plot.reindex q15 _ q14 _ _ (@Plot.reindex q10 _ q14 _ q12 q13 q15 q16) q20 q21) q24 q25) q28 q29 :); have q38 := (fun (q37 : NSA.Obj.El q28.obj) => q17 (ieval q21
        (ieval q25 (ieval q29 q37))) :); have q45 := (fun (q44 : NSA.Obj.El q28.obj) => q22 (ieval q25 (ieval q29 q44)) :); have q48 := (@Plot.reindex _ _ _ _ q47 (@Plot.reindex q20 _ q19 _ q22 q23 q24 q25) q28 q29 :); have q50 := (fun
        (q49 : NSA.Obj.El q28.obj) => q26 (ieval q29 q49) :); (q0 _ _ q33 _ (@Plot.reindex _ _ _ _ _ q35 q28 q29) _ q36 q38 (@Plot.reindex _ _ _ _ q40 q43 q28 q29) q45 q48 q50 (@Plot.reindex q24 _ q19 _ q26 q27 q28 q29) q30 q31 :) :);
        (@plot_fun q24 (fun i => Legal (q12 (ieval q16 (ieval q21 (ieval q25 i))))) (fun i x => Slices (q4 (ieval q7 (ieval q11 (ieval q16 (ieval q21 (ieval q25 i)))))) (q8 (ieval q11 (ieval q16 (ieval q21 (ieval q25 i)))))) q19 q14
        (fun i => instLawTrivialSpaceUnit (Legal (q12 (ieval q16 (ieval q21 (ieval q25 i)))))) (fun i x => instLawHomInternalSpaceDynZoneSpace) (fun j => mk (q12 (ieval q16 (ieval q21 (ieval q25 j)))) (q17 (ieval q21 (ieval q25 j))) (q22
        (ieval q25 j)) (q26 j)) q52 :) :); (@plot_fun q20 (fun i => q12 (ieval q16 (ieval q21 i)) (q8 (ieval q11 (ieval q16 (ieval q21 i)))) = ⊥) (fun i x => Legal (q12 (ieval q16 (ieval q21 i))) → Slices (q4 (ieval q7 (ieval q11 (ieval q16
        (ieval q21 i))))) (q8 (ieval q11 (ieval q16 (ieval q21 i))))) q19 q55 (fun i => instLawTrivialSpaceUnit (q12 (ieval q16 (ieval q21 i)) (q8 (ieval q11 (ieval q16 (ieval q21 i)))) = ⊥)) (fun i x => instLawForallHom) (fun j => mk (q12
        (ieval q16 (ieval q21 j))) (q17 (ieval q21 j)) (q22 j)) q54 :) :); (@plot_fun q15 (fun i => q12 (ieval q16 i) 0 = ⊤) (fun i x => q12 (ieval q16 i) (q8 (ieval q11 (ieval q16 i))) = ⊥ → Legal (q12 (ieval q16 i)) → Slices (q4 (ieval q7
        (ieval q11 (ieval q16 i)))) (q8 (ieval q11 (ieval q16 i)))) q19 q58 (fun i => instLawTrivialSpaceUnit (q12 (ieval q16 i) 0 = ⊤)) (fun i x => instLawForallHom) (fun j => mk (q12 (ieval q16 j)) (q17 j)) q57 :) :); (@plot_fun q10
        (fun i => ∀ (j : NSA.Obj.El (fixed ℕ)), q12 i (j + 1) ≤ q12 i j) (fun i x => q12 i 0 = ⊤ → q12 i (q8 (ieval q11 i)) = ⊥ → Legal (q12 i) → Slices (q4 (ieval q7 (ieval q11 i))) (q8 (ieval q11 i))) q19 q61 (fun i =>
        instLawTrivialSpaceUnit (∀ (j : NSA.Obj.El (fixed ℕ)), q12 i (j + 1) ≤ q12 i j)) (fun i x => instLawForallHom) (fun j => mk (q12 j)) q60 :) :); (@plot_fun q6 (fun i => NSA.Obj.El (fixed ℕ) → Obj.Sub (q4 (ieval q7 i))) (fun i x =>
        (∀ (j : NSA.Obj.El (fixed ℕ)), x (j + 1) ≤ x j) → x 0 = ⊤ → x (q8 i) = ⊥ → Legal x → Slices (q4 (ieval q7 i)) (q8 i)) q14 q64 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun j => mk) q63 :) :); (@plot_fun q2 (fun i =>
        NSA.Obj.El (fixed ℕ)) (fun i x => (U : NSA.Obj.El (fixed ℕ) → Obj.Sub (q4 i)) → (∀ (j : NSA.Obj.El (fixed ℕ)), U (j + 1) ≤ U j) → U 0 = ⊤ → U x = ⊥ → Legal U → Slices (q4 i) x) (internalSpace Dyn) q67 (fun i =>
        instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun j => @mk G κ C (q4 j)) q66 :) :);
        (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {n : NSA.Obj.El (fixed ℕ)} → (U : NSA.Obj.El (fixed ℕ) → Obj.Sub x) → (∀ (j : NSA.Obj.El (fixed ℕ)), U (j + 1) ≤ U j) → U 0 = ⊤ → U n = ⊥ → Legal U → Slices x n)
           (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) q67) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x =>
           instLawForallHom) (fun x => @mk G κ C) q69 :)); intro I X l m k u h d i a b c e t f)
  exact h
theorem legal_U : Legal (@U G κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → NSA.Obj.El (fixed ℕ)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Slices (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).U from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I X l m k u h => (?_ : Plot fun i => (u i).U); exact h

variable (s : Slices V n)

def atLevel (j : ℕˢ) : V.Sector := ⟨_,_,s.desc j⟩
def slice (i : HFin n) := s.atLevel (hval i)

theorem legal_atLevel : Legal (@atLevel G κ C) := by unfold atLevel; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                                       (Sector.legal_mk J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                       (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_U J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                       (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                       (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
                                                       (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_3) ‹Plot x_3›)
                                                       (legal_auto 1 J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_U J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                       (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                       (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) (plot_proof fun i => (x_2
  (ieval r_2 i)).desc (x_3 i))
theorem legal_slice : Legal (@slice G κ C) := by unfold slice; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                                   (legal_atLevel J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                                   (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
                                                   (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
  (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) ‹Plot x_3›))

variable [G.Small (HFin n)]


theorem sum_drop (f : V.Sub → G.R) (l : Legal f) :
    Scale.sum (fun i => f (s.slice i).hi - f (s.slice i).lo) = f ⊤ - f ⊥ := by
  have h := (show Legal (fun j => f (s.U j)) by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_U J) (legal_auto V J)) (legal_auto n J)) (legal_auto s J)) ‹Plot x›)).sum_step n
  rw [s.stop,s.start] at h
  rw [← neg_sub, ← h]
  (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), f (slice s i).hi - f (slice s i).lo = -(f (s.U (hval i + 1)) - f (s.U (hval i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q11 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q4 := (Plot.app (@Sector.legal_hi G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app
        (@legal_slice G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q1 :); have q7 := (Plot.app (Plot.app q5 q6) (@legal_auto _ _ _
        (@instAllLegal G κ C V n) s q1) :); have q8 := (Plot.app (@Scale.legal_sub G q1) (Plot.app (l q1) (Plot.app q4 (Plot.app q7 q3))) :); have q9 := (Plot.app (@Sector.legal_lo G κ C q1) (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q1) :); (Plot.app q8 (Plot.app (l q1) (Plot.app q9 (Plot.app q7 q3))) :)
      have q12 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f
        (slice s i).hi - f (slice s i).lo) q11
      have q13 := @Scale.small_hFinite _ _ qi1
      have q14 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
      have q15 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q14
      have q16 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => f (slice s i).hi - f (slice s i).lo) q12
      have q31 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      have q39 := fun (q18 : Probe) (q19 : NSA.Obj.El q18.obj → NSA.Obj.El (HFin n)) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q18 :); have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q18 :); have q23 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q18 :); have q24 := (Plot.app (Plot.app (Plot.app (@legal_U G κ C q18) q21) q22) q23 :); have q27 := (fun (q25 : NSA.Obj.El q18.obj) =>
        @instAddHy._proof_1 ℕ instAddNat (hval (q19 q25)) 1 :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q18 :); have q30 := (fun (q29 : NSA.Obj.El q18.obj) => @hval._proof_1 n
        (q19 q29) :); have q32 := (@legal_auto _ _ _ q31 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q18 :); have q33 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q32 q20 :);
        have q34 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q19 i)) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q33) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q18 :);
        have q36 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q34 q35) :); have q37 := (Plot.app (@Scale.legal_sub G q18) (Plot.app (l q18) (Plot.app q24 q36)) :);
        have q38 := (@Plot.app _ _ _ _ _ _ _ _ q24 (fun i => hval (q19 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q33) :); (Plot.app q37 (Plot.app (l q18) q38) :)
      have q40 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f (s.U
        (hval i + 1)) - f (s.U (hval i))) q39
      have q41 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => f (s.U (hval i + 1)) - f (s.U (hval i))) q40
      have q42 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
      have q43 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ q42
      have q44 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q17 (Sums.neg _ q41) True.intro q0))
  intro i
  rw [neg_sub]; rfl

theorem dim : Scale.sum (fun i => (s.slice i).obj.dim) = V.dim := by
  simp only [Sector.dim_obj,s.sum_drop (l := by exact fun I => Plot.app (Sub.legal_dim I) (legal_auto V I)) Sub.dim,Sub.dim_top,Sub.dim_bot,sub_zero]

theorem dim_down (A : V.Sub) : Scale.sum (fun i => ((s.slice i).down A).dim) = A.dim := by
  simp only [Sector.dim_down,s.sum_drop (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (legal_auto A J)) ‹Plot x›))
    (fun T => (A ⊓ T).dim)]
  simp

theorem tr (X : V.Flag) : Scale.sum (fun i => ((s.slice i).see X).tr) = X.tr := by
  simp only [Sector.tr_see,s.sum_drop (l := by exact fun I => Plot.app (Plot.app (Flag.legal_moment I) (legal_auto V I)) (legal_auto X I)) X.moment]
  simp

abbrev page : C.Obj := Πₕ i, (s.slice i).obj
def printCut (A : V.Sub) : s.page.Sub := Sub.pi (fun i => (s.slice i).down A)

theorem printCut_dim (A : V.Sub) : (s.printCut A).dim = A.dim := by
  rw [printCut,Sub.dim_pi (hA := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J) (legal_auto V J)) (legal_auto n J))
    (legal_auto s J)) ‹Plot x›)) (hU := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sector.legal_down J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J) (legal_auto V J))
                                             (legal_auto n J)) (legal_auto s J)) ‹Plot x›)) (legal_auto A J)) (fun i => (s.slice i).down A),s.dim_down]

def showMap : CutMap V s.page where
  toFun := s.printCut
  mono := fun _ _ h => Sub.pi_mono (hA := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J) (legal_auto V J)) (legal_auto n J))
    (legal_auto s J)) ‹Plot x›)) (hV := by rename_i p4_1 p4_2 p4_3; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sector.legal_down J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J)
                                             (legal_auto V J)) (legal_auto n J)) (legal_auto s J)) ‹Plot x›)) (legal_auto p4_3 J)) (fun i => (s.slice i).down_mono h)
  bot := by simp [printCut]
  top := by simp only [printCut,Sector.down_top]; exact Sub.pi_top (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J)
    (legal_auto V J)) (legal_auto n J)) (legal_auto s J)) ‹Plot x›))
  legal := by unfold printCut; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pi J) (legal_auto (HFin n) J)) (plot_proof fun i => ‹Scale.Small G (HFin n)›)) (plot_fun fun J_1 r x a => Plot.app
                (Plot.app (Sector.legal_obj J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J_1) (legal_auto V J_1)) (legal_auto n J_1)) (legal_auto s J_1)) ‹Plot x›))) (plot_fun fun J_1 r x_1 a => Plot.app
    (Plot.app (Plot.app (Sector.legal_down J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J_1) (legal_auto V J_1)) (legal_auto n J_1)) (legal_auto s J_1)) ‹Plot x_1›)) (Plot.app (Plot.asLegal ‹Plot x› J_1)
    (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))

theorem leak (A B : V.Sub) :
    (s.showMap A).leak (s.showMap B) ≤ A.leak B := by
  rw [Sub.leak, Sub.leak]
  change (s.printCut A).dim - _ ≤ _
  rw [printCut_dim]
  gcongr
  rw [← s.printCut_dim (A ⊓ B)]
  exact Sub.dim_mono (le_inf (s.showMap.mono inf_le_left) (s.showMap.mono inf_le_right))

/-- Graded flag (induced on each slice, taken together in one page). -/
def issue := s.showMap.map
theorem issue_eq (X : V.Flag) :
    s.issue X = Flag.pi (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J) (legal_auto V J)) (legal_auto n J))
      (legal_auto s J)) ‹Plot x›)) (lx := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice J) (legal_auto V J))
                                               (legal_auto n J)) (legal_auto s J)) ‹Plot x›)) (legal_auto X J)) (fun i => (s.slice i).see X) := by
  ext1 t; rfl

variable (X Y : V.Flag)

theorem over : (s.issue X).over (s.issue Y) ≤ X.over Y := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak ((issue s X).cut t) ((issue s Y).cut t) ≤ Sub.leak (X.cut t) (Y.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Flag.over_layer G κ C (page s) (issue s X) (issue s Y)
      have q2 := congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q1) (@Flag.over_layer G κ C V X Y)
      have q6 := fun (q3 : NSA.Obj.El (fixed ℝ)) => have q4 := (@Flag.overDensity_val G κ C (page s) (issue s X) (issue s Y) q3 :); have q5 := (congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q4) (@Flag.overDensity_val G κ C V X Y q3) :);
        (Eq.mpr (id q5) (q0 q3) :)
      have q7 := @Piece.Layer.both G (Flag.overDensity (issue s X) (issue s Y)) (Flag.overDensity X Y) LE.le Piece.Layer.instRuleLeR q6
      exact Eq.mpr (id q2) q7); intro t); exact s.leak ..

theorem owe (t : G.R) : (s.issue X).owe (s.issue Y) t ≤ X.owe Y t := by
  rw [← Scale.res_val t, Flag.owe_eq _ _ t.mod, Flag.owe_eq _ _ t.mod,issue, ← CutMap.map_shift]
  exact s.over ..

theorem excess (r : G.R) : Scale.sum
    (fun i => ((s.slice i).see X).excess ((s.slice i).see Y) r) ≤ X.excess Y r := by
  suffices (s.issue X).excess (s.issue Y) r ≤ X.excess Y r from by
    rwa [issue_eq,issue_eq,Flag.excess_pi] at this
  exact add_le_add
    (pow_le_pow_left₀ (Arena.Pt.tail_nonneg ..)
      (Arena.Pt.tail_le_of_owe_le _ _ _ _ _ (fun _ _ => s.owe X Y _)) 2)
    (pow_le_pow_left₀ (Arena.Pt.tail_nonneg ..)
      (Arena.Pt.tail_le_of_owe_le _ _ _ _ _ (fun _ _ => s.owe Y X _)) 2)

theorem d_sq : Scale.sum
    (fun i => ((s.slice i).see X).d ((s.slice i).see Y)^2) ≤ X.d Y ^ 2 := by
  have e : (s.issue X).d (s.issue Y) ≤ X.d Y :=
    Arena.Pt.d_le_of_owe_le _ _ _ _ (fun _ _ => s.owe ..) (fun _ _ => s.owe ..)
  have := pow_le_pow_left₀ (Flag.d_nonneg ..) e 2
  rwa [issue_eq,issue_eq,Flag.d_sq_pi] at this

set_option maxHeartbeats 4000000 in
theorem norm_sq : Scale.sum
    (fun i => ((s.slice i).see X).norm^2) = X.norm^2 := by
  -- double integrate
  simp only [← Flag.d_zero, Flag.d_sq_pair, Flag.pair_zero, add_zero,mul_zero,sub_zero]
  unfold Flag.pair
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (@reval (HFin n) G (@HMeasure.count (HFin n) (@HFinset.univ (HFin n) (Scale.small_hFinite G (HFin n)))) (@Scale.instModMassCountOfLight (HFin n) G (@HFinset.univ (HFin n)
     (Scale.small_hFinite G (HFin n))) Scale.sum._proof_1) (fun i => Flag.moment (Sector.see (slice s i) X) ((Sector.see (slice s i) X).cut t) - Flag.moment (Sector.see (slice s i) X) (Flag.cut 0 t))) (Flag.moment X
     (X.cut t) - Flag.moment X (Flag.cut 0 t)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q9 := fun (q2 : NSA.Obj.El (HFin n)) => have q5 := (@Flag.instAllLegal G κ C (Sector.obj (slice s q2)) :); have q8 := (fun (q3 : Probe) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj (slice s q2)) q3 :);
        have q6 := (@legal_auto _ _ _ q5 (Sector.see (slice s q2) X) q3 :); (Plot.app (Plot.app (@Flag.legal_moment G κ C q3) q4) q6 :) :); (Flag.lift_layer (Sector.see (slice s q2) X) _ q8 :)
      have q10 := @Scale.small_hFinite _ _ qi1
      have q11 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
      have q12 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q11
      have q36 := @Flag.legal_moment G κ C
      have q37 := @legal_auto _ _ _ (@Obj.instAllLegal G κ C)
      have q38 := @Flag.instAllLegal G κ C
      have q40 := fun (q13 : Probe) => have q35 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q13.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El (HFin n)) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q14 :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q14 :); have q20 := (Plot.app (Plot.app (@legal_slice G κ C q14) q18) q19 :); have q21 := (@legal_auto _ _ _
        (@instAllLegal G κ C V n) s q14 :); have q22 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q14) q18) (Plot.app (Plot.app q20 q21) q17) :); have q23 := (Plot.app (Plot.app (@Sector.legal_see G κ C q14) q18) (Plot.app
        (Plot.app q20 q21) q17) :); have q24 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q14 :); have q25 := (Plot.app (Plot.app (@Flag.legal_density G κ C q14) q22) (Plot.app q23 q24) :); have q26 := (Plot.app (Plot.app
        (@Flag.legal_moment G κ C q14) q22) (Plot.app q23 q24) :); have q33 := (fun (q27 : NSA.Obj.El q14.obj) (q28 : Probe) => have q29 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj (slice s (q16 q27))) q28 :);
        have q30 := (@Flag.instAllLegal G κ C (Sector.obj (slice s (q16 q27))) :); have q31 := (@legal_auto _ _ _ q30 (Sector.see (slice s (q16 q27)) X) q28 :); (Plot.app (Plot.app (@Flag.legal_moment G κ C q28) q29) q31 :) :);
        (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q25 q26) q33 (@plot_proof q14 _ q33) :) :); (@plot_fun q13 (fun i => NSA.Obj.El (HFin n)) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn (HFin n))
                                                                                            (fun i x => Piece.instLawSpace) (fun i i_1 => Flag.density (Sector.see (slice s i_1) X) (Flag.moment (Sector.see (slice s i_1) X)) fun I => Plot.app
                                                                                            (Plot.app (q36 I) (q37 (Sector.obj (slice s i_1)) I)) (legal_auto (Sector.see (slice s i_1) X) I)) q35 :)
      have q41 := Eq.trans (@reval.congr_simp _ _ _ _ rfl q1 _ _ (funext q9)) (Eq.symm (@Piece.integral_mix _ _ _ q1 q12 _ q40))
      have q46 := fun (q42 : Probe) => have q43 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q42 :); have q44 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q42 :); (Plot.app (Plot.app (@Flag.legal_moment G κ C q42) q43) q44 :)
      have q47 := congr (@congrArg _ (Scale.R G → Prop) _ _ Eq q41) (Flag.lift_layer X _ q46)
      have q50 := fun (q48 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q48 ((Piece.mix (HMeasure.count (HFinset.univ (HFin n))) (fun i => Flag.density (Sector.see (slice s i) X) (Flag.moment (Sector.see (slice s i) X)) fun I =>
        Plot.app (Plot.app (q36 I) (q37 (Sector.obj (slice s i)) I)) (legal_auto (Sector.see (slice s i) X) I)) q40).val q48) ((Flag.density X (Flag.moment X) q46).val q48)) (q0 q48)
      exact Eq.mpr (id q47) (Piece.Layer.both q50)); intro t); unfold Flag.moment; (suffices q0 : ∀ (u : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (@reval (HFin n) G (@HMeasure.count (HFin n) (@HFinset.univ (HFin n) (Scale.small_hFinite G (HFin n)))) (@Scale.instModMassCountOfLight (HFin n) G (@HFinset.univ (HFin n) (Scale.small_hFinite G (HFin n))) Scale.sum._proof_1) (fun (i : NSA.Obj.El (HFin n)) => @HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((Sector.see (slice s i) X).cut t ⊓ (Sector.see (slice s i) X).cut u) - Sub.dim ((Sector.see (slice s i) X).cut t ⊓ Flag.cut 0 u)) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Flag.cut 0 t ⊓ (Sector.see (slice s i) X).cut u)) (@Sub.dim G κ C (Sector.obj (slice s i)) (Flag.cut 0 t ⊓ Flag.cut 0 u))))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (X.cut t ⊓ X.cut u) - Sub.dim (X.cut t ⊓ Flag.cut 0 u)) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Flag.cut 0 t ⊓ X.cut u)) (@Sub.dim G κ C V (Flag.cut 0 t ⊓ Flag.cut 0 u)))) from (by
                                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                                       rename_i qi1
                                                                                       have q1 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
                                                                                       let q9 := C.zoneSpace
                                                                                       let q16 : (Space.{1}) := Space.witness (internalSpace Dyn)
                                                                                       have q34 := @Sub.legal_dim G κ C
                                                                                       have q35 := @legal_auto _ _ _ (@Obj.instAllLegal G κ C)
                                                                                       have q36 := @Sub.legal_inf G κ C
                                                                                       have q37 := @Sub.instAllLegal G κ C
                                                                                       have q38 : (∀ (q2 : NSA.Obj.El (HFin n)), ((Flag.lift (Sector.see (slice s q2) X) fun b => Sub.dim ((Sector.see (slice s q2) X).cut t ⊓ b)) - Flag.lift
                                                                                         (Sector.see (slice s q2) X) fun b => Sub.dim (Flag.cut 0 t ⊓ b)) = Piece.integral ((Flag.density (Sector.see (slice s q2) X) (fun b => Sub.dim
                                                                                         ((Sector.see (slice s q2) X).cut t ⊓ b)) fun I => plot_fun fun J r x a => Plot.app (Plot.app (q34 J) (q35 (Sector.obj (slice s q2)) J)) (Plot.app
                                                                                         (Plot.app (Plot.app (q36 J) (q35 (Sector.obj (slice s q2)) J)) (legal_auto ((Sector.see (slice s q2) X).cut t) J)) a)) - Flag.density (Sector.see
                                                                                         (slice s q2) X) (fun b => Sub.dim (Flag.cut 0 t ⊓ b)) fun I => plot_fun fun J r x a => Plot.app (Plot.app (q34 J) (q35 (Sector.obj (slice s q2)) J))
                                                                                         (Plot.app (Plot.app (Plot.app (q36 J) (q35 (Sector.obj (slice s q2)) J)) (legal_auto (Flag.cut 0 t) J)) a))) := fun (q2 : NSA.Obj.El (HFin n)) =>
                                                                                         let q7 := (slice s q2 :); let q11 := (Sector.see q7 X :); have q18 := (fun (q3 : Probe) => have q15 := (fun (q4 : Probe) (q5 : NSA.Obj.El
                                                                                         (Arr q4.obj q3.obj)) (q6 : NSA.Obj.El q4.obj → Obj.Sub (Sector.obj q7)) (q8 : Plot q6) => have q10 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C)
                                                                                         (Sector.obj q7) q4 :); have q12 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C (Sector.obj q7)) (q11.cut t) q4 :); have q13 := (Plot.app (Plot.app
                                                                                         (@Sub.legal_inf G κ C q4) q10) q12 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q4) q10) (Plot.app q13 q8) :) :); (@plot_fun q3 (fun i => Obj.Sub
                                                                                         (Sector.obj q7)) (fun i x => Scale.R G) q9 q16 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim
                                                                                         (q11.cut t ⊓ b)) q15 :) :); have q19 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub (Flag.lift_layer q11 _ q18) :); have q31 := (fun
                                                                                         (q20 : Probe) => have q29 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q20.obj)) (q23 : NSA.Obj.El q21.obj → Obj.Sub (Sector.obj q7))
                                                                                         (q24 : Plot q23) => have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj q7) q21 :); have q26 := (@legal_auto _ _ _
                                                                                         (@Sub.instAllLegal G κ C (Sector.obj q7)) (Flag.cut 0 t) q21 :); have q27 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q21) q25) q26 :); (Plot.app
                                                                                         (Plot.app (@Sub.legal_dim G κ C q21) q25) (Plot.app q27 q24) :) :); (@plot_fun q20 (fun i => Obj.Sub (Sector.obj q7)) (fun i x => Scale.R G) q9 q16
                                                                                         (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim (Flag.cut 0 t ⊓ b)) q29 :) :);
                                                                                         have q32 := (@Piece.integral_sub G (Flag.density q11 (fun b => Sub.dim (q11.cut t ⊓ b)) q18) (Flag.density q11 (fun b => Sub.dim
                                                                                         (Flag.cut 0 t ⊓ b)) q31) :); (Eq.trans (congr q19 (Flag.lift_layer q11 _ q31)) (Eq.symm q32) :)
                                                                                       have q39 := @reval.congr_simp _ _ _ _ rfl q1 _ _ (funext q38)
                                                                                       have q40 := @Scale.small_hFinite _ _ qi1
                                                                                       have q41 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
                                                                                       have q42 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q41
                                                                                       have q124 := fun (q43 : Probe) => have q122 := (fun (q44 : Probe) (q45 : NSA.Obj.El (Arr q44.obj q43.obj)) (q46 : NSA.Obj.El q44.obj → NSA.Obj.El
                                                                                         (HFin n)) (q47 : Plot q46) => have q48 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q44 :); have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                         (fixed ℕ)) n q44 :); have q50 := (Plot.app (Plot.app (@legal_slice G κ C q44) q48) q49 :); have q51 := (@legal_auto _ _ _
                                                                                         (@instAllLegal G κ C V n) s q44 :); have q52 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q44) q48) (Plot.app (Plot.app q50 q51) q47) :);
                                                                                         have q53 := (Plot.app (Plot.app (@Sector.legal_see G κ C q44) q48) (Plot.app (Plot.app q50 q51) q47) :); have q54 := (@legal_auto _ _ _
                                                                                         (@Flag.instAllLegal G κ C V) X q44 :); have q55 := (Plot.app (Plot.app (@Flag.legal_density G κ C q44) q52) (Plot.app q53 q54) :); have q73 := (fun
                                                                                         (q56 : Probe) (q57 : NSA.Obj.El (Arr q56.obj q44.obj)) (q58 : (j : NSA.Obj.El q56.obj) → Obj.Sub (Sector.obj (slice s (q46 (ieval q57 j)))))
                                                                                         (q59 : Plot q58) => have q60 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q56 :); have q61 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                         (fixed ℕ)) n q56 :); have q62 := (Plot.app (Plot.app (@legal_slice G κ C q56) q60) q61 :); have q63 := (@legal_auto _ _ _
                                                                                         (@instAllLegal G κ C V n) s q56 :); have q64 := (Plot.app (@legal_ieval_const q56.obj q44.obj q57 q56) (plot_id q56) :); have q65 := (Plot.app
                                                                                         (Plot.app q62 q63) (Plot.app (Plot.asLegal q47 q56) q64) :); have q66 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q56) q60) q65 :);
                                                                                         have q67 := (Plot.app (Plot.app (@Sector.legal_see G κ C q56) q60) q65 :); have q68 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q56 :);
                                                                                         have q69 := (Plot.app (Plot.app (@Flag.legal_cut G κ C q56) q66) (Plot.app q67 q68) :); have q70 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                         (fixed ℝ)) t q56 :); have q71 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q56) q66) (Plot.app q69 q70) :); (Plot.app (Plot.app
                                                                                         (@Sub.legal_dim G κ C q56) q66) (Plot.app q71 q59) :) :); have q74 := (@plot_fun q44 (fun i => Obj.Sub (Sector.obj (slice s (q46 i)))) (fun i x =>
                                                                                         Scale.R G) q9 q16 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim ((Sector.see (slice s
                                                                                         (q46 i)) X).cut t ⊓ b)) q73 :); have q88 := (fun (q75 : NSA.Obj.El q44.obj) (q76 : Probe) => have q82 := (@Sub.instAllLegal G κ C (Sector.obj (slice s
                                                                                         (q46 q75))) :); have q86 := (fun (q77 : Probe) (q78 : NSA.Obj.El (Arr q77.obj q76.obj)) (q79 : NSA.Obj.El q77.obj → Obj.Sub (Sector.obj (slice s
                                                                                         (q46 q75)))) (q80 : Plot q79) => have q81 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj (slice s (q46 q75))) q77 :);
                                                                                         have q83 := (@legal_auto _ _ _ q82 ((Sector.see (slice s (q46 q75)) X).cut t) q77 :); have q84 := (Plot.app (Plot.app
                                                                                         (@Sub.legal_inf G κ C q77) q81) q83 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q77) q81) (Plot.app q84 q80) :) :); (@plot_fun q76 (fun i => Obj.Sub
                                                                                         (Sector.obj (slice s (q46 q75)))) (fun i x => Scale.R G) q9 q16 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                                                         (fun i b => Sub.dim ((Sector.see (slice s (q46 q75)) X).cut t ⊓ b)) q86 :) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q55 q74) q88
                                                                                         (@plot_proof q44 _ q88) :); have q105 := (fun (q90 : Probe) (q91 : NSA.Obj.El (Arr q90.obj q44.obj)) (q92 : (j : NSA.Obj.El q90.obj) → Obj.Sub
                                                                                         (Sector.obj (slice s (q46 (ieval q91 j))))) (q93 : Plot q92) => have q94 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q90 :);
                                                                                         have q95 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q90 :); have q96 := (Plot.app (Plot.app (@legal_slice G κ C q90) q94) q95 :);
                                                                                         have q97 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q90 :); have q98 := (Plot.app (@legal_ieval_const q90.obj q44.obj q91 q90) (plot_id q90) :);
                                                                                         have q99 := (Plot.app (Plot.app q96 q97) (Plot.app (Plot.asLegal q47 q90) q98) :); have q100 := (Plot.app (Plot.app
                                                                                         (@Sector.legal_obj G κ C q90) q94) q99 :); have q101 := (Plot.app (Plot.app (@Flag.legal_cut G κ C q90) q100) (Plot.app
                                                                                         (@Flag.legal_zero G κ C q90) q100) :); have q102 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) t q90 :); have q103 := (Plot.app (Plot.app
                                                                                         (@Sub.legal_inf G κ C q90) q100) (Plot.app q101 q102) :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q90) q100) (Plot.app q103 q93) :) :);
                                                                                         have q106 := (@plot_fun q44 (fun i => Obj.Sub (Sector.obj (slice s (q46 i)))) (fun i x => Scale.R G) q9 q16 (fun i => Sub.instLawZoneSpace) (fun i x =>
                                                                                         Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim (Flag.cut 0 t ⊓ b)) q105 :); have q119 := (fun (q107 : NSA.Obj.El q44.obj)
                                                                                         (q108 : Probe) => have q114 := (@Sub.instAllLegal G κ C (Sector.obj (slice s (q46 q107))) :); have q117 := (fun (q109 : Probe) (q110 : NSA.Obj.El
                                                                                         (Arr q109.obj q108.obj)) (q111 : NSA.Obj.El q109.obj → Obj.Sub (Sector.obj (slice s (q46 q107)))) (q112 : Plot q111) => have q113 := (@legal_auto _ _ _
                                                                                         (@Obj.instAllLegal G κ C) (Sector.obj (slice s (q46 q107))) q109 :); have q115 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q109) q113)
                                                                                         (@legal_auto _ _ _ q114 (Flag.cut 0 t) q109) :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q109) q113) (Plot.app q115 q112) :) :); (@plot_fun q108
                                                                                         (fun i => Obj.Sub (Sector.obj (slice s (q46 q107)))) (fun i x => Scale.R G) q9 q16 (fun i => Sub.instLawZoneSpace) (fun i x =>
                                                                                         Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim (Flag.cut 0 t ⊓ b)) q117 :) :); have q120 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                         (Plot.app q55 q106) q119 (@plot_proof q44 _ q119) :); (Plot.app (Plot.app (@Piece.legal_sub G q44) q89) q120 :) :);
                                                                                         (@plot_fun q43 (fun i => NSA.Obj.El (HFin n)) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn (HFin n))
                                                                                            (fun i x => Piece.instLawSpace) (fun i i_1 => (Flag.density (Sector.see (slice s i_1) X) (fun b => Sub.dim ((Sector.see (slice s i_1) X).cut t ⊓ b))
                                                                                            fun I => plot_fun fun J r x a => Plot.app (Plot.app (q34 J) (q35 (Sector.obj (slice s i_1)) J)) (Plot.app (Plot.app (Plot.app (q36 J) (q35
                                                                                            (Sector.obj (slice s i_1)) J)) (legal_auto ((Sector.see (slice s i_1) X).cut t) J)) a)) - Flag.density (Sector.see (slice s i_1) X) (fun b =>
                                                                                            Sub.dim (Flag.cut 0 t ⊓ b)) fun I => plot_fun fun J r x a => Plot.app (Plot.app (q34 J) (q35 (Sector.obj (slice s i_1)) J)) (Plot.app (Plot.app
                                                                                            (Plot.app (q36 J) (q35 (Sector.obj (slice s i_1)) J)) (legal_auto (Flag.cut 0 t) J)) a)) q122 :)
                                                                                       have q125 := Eq.symm (@Piece.integral_mix _ _ _ q1 q42 _ q124)
                                                                                       have q126 := @congrArg _ (Scale.R G → Prop) _ _ Eq (Eq.trans q39 q125)
                                                                                       have q138 := fun (q127 : Probe) => have q136 := (fun (q128 : Probe) (q129 : NSA.Obj.El (Arr q128.obj q127.obj)) (q130 : NSA.Obj.El q128.obj → Obj.Sub V)
                                                                                         (q131 : Plot q130) => have q132 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q128 :); have q133 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V)
                                                                                         (X.cut t) q128 :); have q134 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q128) q132) q133 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q128) q132)
                                                                                         (Plot.app q134 q131) :) :); (@plot_fun q127 (fun i => Obj.Sub V) (fun i x => Scale.R G) q9 q16 (fun i => Sub.instLawZoneSpace) (fun i x =>
                                                                                                                        Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim (X.cut t ⊓ b)) q136 :)
                                                                                       have q139 := @congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub (Flag.lift_layer X _ q138)
                                                                                       have q151 := fun (q140 : Probe) => have q149 := (fun (q141 : Probe) (q142 : NSA.Obj.El (Arr q141.obj q140.obj)) (q143 : NSA.Obj.El q141.obj → Obj.Sub V)
                                                                                         (q144 : Plot q143) => have q145 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q141 :); have q146 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V)
                                                                                         (Flag.cut 0 t) q141 :); have q147 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q141) q145) q146 :); (Plot.app (Plot.app
                                                                                         (@Sub.legal_dim G κ C q141) q145) (Plot.app q147 q144) :) :);
                                                                                         (@plot_fun q140 (fun i => Obj.Sub V) (fun i x => Scale.R G) q9 q16 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                                                            (fun i b => Sub.dim (Flag.cut 0 t ⊓ b)) q149 :)
                                                                                       let q152 := Flag.density X (fun b => Sub.dim (X.cut t ⊓ b)) q138
                                                                                       let q153 := Flag.density X (fun b => Sub.dim (Flag.cut 0 t ⊓ b)) q151
                                                                                       have q154 := Eq.trans (congr q139 (Flag.lift_layer X _ q151)) (Eq.symm (@Piece.integral_sub G q152 q153))
                                                                                       let q185 := Piece.mix (HMeasure.count (HFinset.univ (HFin n))) (fun i => (Flag.density (Sector.see (slice s i) X) (fun b => Sub.dim ((Sector.see
                                                                                         (slice s i) X).cut t ⊓ b)) fun I => plot_fun fun J r x a => Plot.app (Plot.app (q34 J) (q35 (Sector.obj (slice s i)) J)) (Plot.app (Plot.app (Plot.app
                                                                                         (q36 J) (q35 (Sector.obj (slice s i)) J)) (legal_auto ((Sector.see (slice s i) X).cut t) J)) a)) - Flag.density (Sector.see (slice s i) X) (fun b =>
                                                                                         Sub.dim (Flag.cut 0 t ⊓ b)) fun I => plot_fun fun J r x a => Plot.app (Plot.app (q34 J) (q35 (Sector.obj (slice s i)) J)) (Plot.app (Plot.app (Plot.app
                                                                                         (q36 J) (q35 (Sector.obj (slice s i)) J)) (legal_auto (Flag.cut 0 t) J)) a)) q124
                                                                                       have q188 := fun (q155 : NSA.Obj.El (fixed ℝ)) => have q183 : (∀ (q156 : NSA.Obj.El (HFin n)), ((Flag.density (Sector.see (slice s q156) X) (fun b =>
                                                                                                                                           Sub.dim ((Sector.see (slice s q156) X).cut t ⊓ b)) fun I => plot_fun fun J r x a => Plot.app
                                                                                                                                           (Plot.app (q34 J) (q35 (Sector.obj (slice s q156)) J)) (Plot.app (Plot.app (Plot.app (q36 J) (q35
                                                                                                                                           (Sector.obj (slice s q156)) J)) (legal_auto ((Sector.see
                                                                                                                                           (slice s q156) X).cut t) J)) a)) - Flag.density (Sector.see (slice s q156) X) (fun b => Sub.dim
                                                                                                                                           (Flag.cut 0 t ⊓ b)) fun I => plot_fun fun J r x a => Plot.app (Plot.app (q34 J) (q35 (Sector.obj
                                                                                                                                           (slice s q156)) J)) (Plot.app (Plot.app (Plot.app (q36 J) (q35 (Sector.obj (slice s q156)) J))
                                                                                                                                           (legal_auto (Flag.cut 0 t) J)) a)).val q155 = (Flag.density (Sector.see (slice s q156) X) (fun b =>
                                                                                                                                           Sub.dim ((Sector.see (slice s q156) X).cut t ⊓ b)) fun I => plot_fun fun J r x a => Plot.app
                                                                                                                                           (Plot.app (q34 J) (q35 (Sector.obj (slice s q156)) J)) (Plot.app (Plot.app (Plot.app (q36 J) (q35
                                                                                                                                           (Sector.obj (slice s q156)) J)) (legal_auto ((Sector.see
                                                                                                                                           (slice s q156) X).cut t) J)) a)).val q155 - (Flag.density (Sector.see (slice s q156) X) (fun b =>
                                                                                                                                           Sub.dim (Flag.cut 0 t ⊓ b)) fun I => plot_fun fun J r x a => Plot.app (Plot.app (q34 J) (q35
                                                                                                                                           (Sector.obj (slice s q156)) J)) (Plot.app (Plot.app (Plot.app (q36 J) (q35 (Sector.obj
                                                                                                                                           (slice s q156)) J)) (legal_auto (Flag.cut 0 t) J)) a)).val q155) := (fun (q156 : NSA.Obj.El
                                                                                         (HFin n)) => let q157 := (slice s q156 :); have q169 := (fun (q158 : Probe) => have q167 := (fun (q159 : Probe) (q160 : NSA.Obj.El
                                                                                         (Arr q159.obj q158.obj)) (q161 : NSA.Obj.El q159.obj → Obj.Sub (Sector.obj q157)) (q162 : Plot q161) => have q163 := (@legal_auto _ _ _
                                                                                         (@Obj.instAllLegal G κ C) (Sector.obj q157) q159 :); have q164 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C (Sector.obj q157))
                                                                                         ((Sector.see q157 X).cut t) q159 :); have q165 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q159) q163) q164 :); (Plot.app (Plot.app
                                                                                         (@Sub.legal_dim G κ C q159) q163) (Plot.app q165 q162) :) :); (@plot_fun q158 (fun i => Obj.Sub (Sector.obj q157)) (fun i x => Scale.R G) q9 q16
                                                                                         (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim ((Sector.see q157 X).cut t ⊓ b)) q167 :) :);
                                                                                         have q181 := (fun (q170 : Probe) => have q179 := (fun (q171 : Probe) (q172 : NSA.Obj.El (Arr q171.obj q170.obj)) (q173 : NSA.Obj.El q171.obj → Obj.Sub
                                                                                         (Sector.obj q157)) (q174 : Plot q173) => have q175 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj q157) q171 :);
                                                                                         have q176 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C (Sector.obj q157)) (Flag.cut 0 t) q171 :); have q177 := (Plot.app (Plot.app
                                                                                         (@Sub.legal_inf G κ C q171) q175) q176 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q171) q175) (Plot.app q177 q174) :) :); (@plot_fun q170 (fun i =>
                                                                                         Obj.Sub (Sector.obj q157)) (fun i x => Scale.R G) q9 q16 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                                                         (fun i b => Sub.dim (Flag.cut 0 t ⊓ b)) q179 :) :); (@Piece.sub_val G (Flag.density (Sector.see q157 X) (fun b => Sub.dim
                                                                                         ((Sector.see q157 X).cut t ⊓ b)) q169) (Flag.density (Sector.see q157 X) (fun b => Sub.dim (Flag.cut 0 t ⊓ b)) q181) q155 :) :);
                                                                                         have q184 := (@reval.congr_simp _ _ _ _ rfl q1 _ (fun (i : NSA.Obj.El (HFin n)) => @HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim
                                                                                         ((Sector.see (slice s i) X).cut t ⊓ (Sector.see (slice s i) X).cut q155) - Sub.dim ((Sector.see (slice s i) X).cut t ⊓ Flag.cut 0 q155)) (@HSub.hSub
                                                                                         (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Flag.cut 0 t ⊓ (Sector.see (slice s i) X).cut q155)) (@Sub.dim G κ C (Sector.obj (slice s i))
                                                                                         (Flag.cut 0 t ⊓ Flag.cut 0 q155)))) (funext q183) :); have q186 := (@congrArg _ (Scale.R G → Prop) (q185.val q155) _ Eq q184 :); have q187 := (@congr
                                                                                         (Scale.R G) Prop (Eq (q185.val q155)) (@Eq (Scale.R G) (@reval (HFin n) G (HMeasure.count (HFinset.univ (HFin n))) _ (fun (i : NSA.Obj.El (HFin n)) =>
                                                                                         @HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((Sector.see (slice s i) X).cut t ⊓ (Sector.see (slice s i) X).cut q155) - Sub.dim
                                                                                         ((Sector.see (slice s i) X).cut t ⊓ Flag.cut 0 q155)) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Flag.cut 0 t ⊓ (Sector.see
                                                                                         (slice s i) X).cut q155)) (@Sub.dim G κ C (Sector.obj (slice s i)) (Flag.cut 0 t ⊓ Flag.cut 0 q155)))))) ((q152 - q153).val q155) (@HSub.hSub
                                                                                         (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (X.cut t ⊓ X.cut q155) - Sub.dim (X.cut t ⊓ Flag.cut 0 q155)) (@HSub.hSub (Scale.R G) (Scale.R G)
                                                                                         (Scale.R G) _ (Sub.dim (Flag.cut 0 t ⊓ X.cut q155)) (@Sub.dim G κ C V (Flag.cut 0 t ⊓ Flag.cut 0 q155)))) q186 (@Piece.sub_val G q152 q153 q155) :);
                                                                                         (Eq.mpr (id q187) (q0 q155) :)
                                                                                       have q189 := @Piece.Layer.both G q185 (q152 - q153) Eq Piece.Layer.instRuleEqR q188
                                                                                       exact Eq.mpr (id (congr q126 q154)) q189); intro u)
  conv_rhs =>
    rw [← s.dim_down (X.cut t ⊓ _),← s.dim_down (X.cut t ⊓ Flag.cut 0 u),
      ← s.dim_down (Flag.cut 0 t ⊓ X.cut u),
      ← s.dim_down (Flag.cut 0 t ⊓ Flag.cut 0 u)]
  (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), @Eq (Scale.R G) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((Sector.see (slice s i) X).cut t ⊓ (Sector.see (slice s i) X).cut u) - Sub.dim ((Sector.see
     (slice s i) X).cut t ⊓ Flag.cut 0 u)) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Flag.cut 0 t ⊓ (Sector.see (slice s i) X).cut u)) (@Sub.dim G κ C (Sector.obj (slice s i)) (Flag.cut 0 t ⊓ Flag.cut 0 u)))) (Sub.dim
     (Sector.down (slice s i) (X.cut t ⊓ X.cut u)) - Sub.dim (Sector.down (slice s i) (X.cut t ⊓ Flag.cut 0 u)) - (Sub.dim (Sector.down (slice s i) (Flag.cut 0 t ⊓ X.cut u)) - Sub.dim (Sector.down (slice s i)
     (Flag.cut 0 t ⊓ Flag.cut 0 u)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 : (Space.{1}) := internalSpace Dyn
      have q25 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q5 := (Plot.app (@Sector.legal_obj G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (Plot.app
        (@legal_slice G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) n q1 :); have q8 := (Plot.app (Plot.app q6 q7) (@legal_auto _ _ _
        (@instAllLegal G κ C V n) s q1) :); have q9 := (Plot.app (@Sub.legal_dim G κ C q1) (Plot.app q5 (Plot.app q8 q3)) :); have q10 := (Plot.app (@Sub.legal_inf G κ C q1) (Plot.app q5 (Plot.app q8 q3)) :); have q11 := (Plot.app
        (@Flag.legal_cut G κ C q1) (Plot.app q5 (Plot.app q8 q3)) :); have q12 := (Plot.app (@Sector.legal_see G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q13 := (@legal_auto _ _ _
        (@Flag.instAllLegal G κ C V) X q1 :); have q14 := (Plot.app q11 (Plot.app (Plot.app q12 (Plot.app q8 q3)) q13) :); have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) t q1 :); have q16 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed ℝ)) u q1 :); have q17 := (Plot.app (Plot.app q10 (Plot.app q14 q15)) (Plot.app q14 q16) :); have q18 := (Plot.app (@Scale.legal_sub G q1) (Plot.app q9 q17) :); have q19 := (Plot.app
        (@Flag.legal_zero G κ C q1) (Plot.app q5 (Plot.app q8 q3)) :); have q20 := (Plot.app (Plot.app q10 (Plot.app q14 q15)) (Plot.app (Plot.app q11 q19) q16) :); have q21 := (Plot.app (@Scale.legal_sub G q1) (Plot.app q18
        (Plot.app q9 q20)) :); have q22 := (Plot.app q9 (@Plot.app q1 _ _ _ _ _ _ _ (@Plot.app q1 _ _ _ _ _ _ _ q10 _ (@Plot.app q1 _ _ q4 _ _ _ _ (Plot.app q11 q19) _ q15)) _ (Plot.app q14 q16)) :); have q23 := (Plot.app q9
        (@Plot.app q1 _ _ _ _ _ _ _ (@Plot.app q1 _ _ _ _ _ _ _ q10 _ (@Plot.app q1 _ _ q4 _ _ _ _ (Plot.app q11 q19) _ q15)) _ (Plot.app (Plot.app q11 q19) q16)) :); have q24 := (Plot.app (Plot.app (@Scale.legal_sub G q1) q22) q23 :);
        (Plot.app q21 q24 :)
      let q26 := Space.witness q4
      have q27 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El (HFin n)) => @HSub.hSub (Scale.R G) (Scale.R G)
        (Scale.R G) _ (Sub.dim ((Sector.see (slice s i) X).cut t ⊓ (Sector.see (slice s i) X).cut u) - Sub.dim ((Sector.see (slice s i) X).cut t ⊓ Flag.cut 0 u)) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim
        (Flag.cut 0 t ⊓ (Sector.see (slice s i) X).cut u)) (@Sub.dim G κ C (Sector.obj (slice s i)) (Flag.cut 0 t ⊓ Flag.cut 0 u)))) q25
      have q28 := @Scale.small_hFinite _ _ qi1
      let q29 := HMeasure.count (HFinset.univ (HFin n))
      have q30 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      let q31 : ((NSA.Obj.El (HFin n) → Scale.R G) → Scale.R G) := reval q29
      have q32 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
      have q33 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q32
      have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) q31 (instSummatorRElReval q29) (fun (i : NSA.Obj.El (HFin n)) => @HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((Sector.see
        (slice s i) X).cut t ⊓ (Sector.see (slice s i) X).cut u) - Sub.dim ((Sector.see (slice s i) X).cut t ⊓ Flag.cut 0 u)) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Flag.cut 0 t ⊓ (Sector.see (slice s i) X).cut u))
        (@Sub.dim G κ C (Sector.obj (slice s i)) (Flag.cut 0 t ⊓ Flag.cut 0 u)))) q27
      have q46 := fun (q35 : Probe) (q36 : NSA.Obj.El q35.obj → NSA.Obj.El (HFin n)) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q35 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q35 :); have q40 := (Plot.app (Plot.app (@legal_slice G κ C q35) q38) q39 :); have q41 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q35 :); have q42 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q35) q38)
        (Plot.app (Plot.app q40 q41) q37) :); have q43 := (Plot.app (Plot.app (@Sector.legal_down G κ C q35) q38) (Plot.app (Plot.app q40 q41) q37) :); have q44 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) (X.cut t ⊓ X.cut u) q35 :);
        (Plot.app (Plot.app (@Sub.legal_dim G κ C q35) q42) (Plot.app q43 q44) :)
      have q47 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Sector.down (slice s i) (X.cut t ⊓ X.cut u))) q46
      have q48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) q31 (instSummatorRElReval q29) (fun i => Sub.dim (Sector.down (slice s i) (X.cut t ⊓ X.cut u))) q47
      have q60 := fun (q49 : Probe) (q50 : NSA.Obj.El q49.obj → NSA.Obj.El (HFin n)) (q51 : Plot q50) => have q52 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q49 :); have q53 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q49 :); have q54 := (Plot.app (Plot.app (@legal_slice G κ C q49) q52) q53 :); have q55 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q49 :); have q56 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q49) q52)
        (Plot.app (Plot.app q54 q55) q51) :); have q57 := (Plot.app (Plot.app (@Sector.legal_down G κ C q49) q52) (Plot.app (Plot.app q54 q55) q51) :); have q58 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V)
        (X.cut t ⊓ Flag.cut 0 u) q49 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q49) q56) (Plot.app q57 q58) :)
      have q61 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Sector.down (slice s i) (X.cut t ⊓ Flag.cut 0 u))) q60
      have q62 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) q31 (instSummatorRElReval q29) (fun i => Sub.dim (Sector.down (slice s i) (X.cut t ⊓ Flag.cut 0 u))) q61
      have q74 := fun (q63 : Probe) (q64 : NSA.Obj.El q63.obj → NSA.Obj.El (HFin n)) (q65 : Plot q64) => have q66 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q63 :); have q67 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q63 :); have q68 := (Plot.app (Plot.app (@legal_slice G κ C q63) q66) q67 :); have q69 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q63 :); have q70 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q63) q66)
        (Plot.app (Plot.app q68 q69) q65) :); have q71 := (Plot.app (Plot.app (@Sector.legal_down G κ C q63) q66) (Plot.app (Plot.app q68 q69) q65) :); have q72 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V)
        (Flag.cut 0 t ⊓ X.cut u) q63 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q63) q70) (Plot.app q71 q72) :)
      have q75 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Sector.down (slice s i) (Flag.cut 0 t ⊓ X.cut u))) q74
      have q76 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) q31 (instSummatorRElReval q29) (fun i => Sub.dim (Sector.down (slice s i) (Flag.cut 0 t ⊓ X.cut u))) q75
      have q88 := fun (q77 : Probe) (q78 : NSA.Obj.El q77.obj → NSA.Obj.El (HFin n)) (q79 : Plot q78) => have q80 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q77 :); have q81 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) n q77 :); have q82 := (Plot.app (Plot.app (@legal_slice G κ C q77) q80) q81 :); have q83 := (@legal_auto _ _ _ (@instAllLegal G κ C V n) s q77 :); have q84 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q77) q80)
        (Plot.app (Plot.app q82 q83) q79) :); have q85 := (Plot.app (Plot.app (@Sector.legal_down G κ C q77) q80) (Plot.app (Plot.app q82 q83) q79) :); have q86 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V)
        (Flag.cut 0 t ⊓ Flag.cut 0 u) q77 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q77) q84) (Plot.app q85 q86) :)
      have q89 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) q4 q26 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim (Sector.down (slice s i)
        (Flag.cut 0 t ⊓ Flag.cut 0 u))) q88
      have q90 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) q31 (instSummatorRElReval q29) (fun i => Sub.dim (Sector.down (slice s i) (Flag.cut 0 t ⊓ Flag.cut 0 u))) q89
      have q91 := Sums.sub _ (Sums.sub _ q48 q62) (Sums.sub _ q76 q90)
      have q92 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
      have q93 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q33 q30 _ q92
      have q94 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq q31 false) _ _ _ _ q34 q91 True.intro q0)); intro i
  have e (W : C.Obj) (w : W.Flag) :
      w.cut t ⊓ w.cut u = w.cut (max t u) := by
    rcases le_total t u with h|h
    · rw [max_eq_right h]; exact inf_eq_right.mpr (w.antitone h)
    · rw [max_eq_left h]; exact inf_eq_left.mpr (w.antitone h)
  rw [e _ ((s.slice i).see X),e _ X]
  simp only [Sector.cut_see,Flag.cut_zero]
  split_ifs <;> simp

end Slices
end OAI.NumberTheory.RankCircuits.HX.Obj
