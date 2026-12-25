-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.HX.Peel
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.HX.Factor
public import OAI.NumberTheory.RankCircuits.HX.PiMap

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {V : C.Obj}

/-- Triangular solve in HX: blocks at equal weight diagonal.
By peel and injectivity → bijectivity on endomorphisms. -/
theorem bijective_of_lower {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}
    (D : (Πₕ i, A i) ⟶ₕ Πₕ i, A i)
    (w : I → ℝˢ)
    (diag : ∀ i, ((eval A i).comp (D.comp (single A i))).Injective)
    (off : ∀ i j, i ≠ j → w i ≤ w j →
      (eval A i).comp (D.comp (single A j)) = 0)
    (hA : Legal A)
    (hw : Legal w) :
    D.Bijective := by
  refine Injective.bijective (injective_iff_dim_le_rank.mpr ?_) le_rfl
  have t := Sub.triangular_rank (hw := by exact fun I => hw I) (hA := by exact fun I => hA I) (hB := by exact fun I => hA I)
    (ha := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun i => A i) J)) (legal_auto (Obj.pi fun i => A i) J)) (legal_auto D J))
                (Plot.app (Plot.app (Plot.app (Plot.app (legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a))
    (hb := by exact fun I_1 => Plot.app (Plot.app (Plot.app (legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hA I_1)) w D.range
    (fun i => D.comp (single A i)) (eval A)
    (fun i => by rw [range,image_comp]; exact image_le_range ..)
    off
  rw [dim_pi (hA := by exact fun I => hA I) A, rank]
  simpa only [rank_of_diag] using t
where
  rank_of_diag i : ((eval A i).comp (D.comp (single A i))).rank = (A i).dim :=
    (diag i).rank

namespace Advance

abbrev Span (n : ℕˢ) := HFin (n+1)

set_option maxHeartbeats 4000000 in
def point (n k : ℕˢ) : Span n :=
  (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ((delta% (delta% ρ.1).2) + 1)) (fun ρ => ⟨min (delta% ρ.2) (delta% (delta% ρ.1).2), ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact Nat.lt_succ_of_le (Nat.min_le_right hpb0.snd hpb0.fst.snd)))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ), min (delta% ρ.2) (delta% (delta% ρ.1).2) < Nat.succ (delta% (delta% ρ.1).2)) ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) k) (Span n) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 q6 q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6
         (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q4 i + 1)
         (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
         ⟨min ρ.2 ρ.1.2, Nat.lt_succ_of_le (Nat.min_le_right ρ.2 ρ.1.2)⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) k) (Span n) (fun i =>
         ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
       exact Transfer.doneClose _ _ q17)))

theorem val_point {n k} (le : k ≤ n) : hval (point n k) = k := by
  (suffices q0 : ∀ {k n : ℕ}, k ≤ n → Fin.val (n := n + OfNat.ofNat (nat_lit 1)) (⟨min k n, point._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit n) k)⟩ : Fin
     (n + OfNat.ofNat (nat_lit 1))) = k from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := n + 1
      have q30 := fun (q16 : ShelfModel.Stage) => have q28 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16 k q17) => have q26 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q16 n q19) => have q21 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q19 (@Transfer.Prog.models_empty q16) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q17 q21 q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _
        (fun i => q19 i + 1) (@Transfer.Prog.models_empty q16) (@Transfer.Prog.rep_read q16 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push q16 _ _ _ _ _ _ _ q21 (@Transfer.tr_std q16 ℕ _))) :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (@Transfer.Prog.fits q16 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, point._proof_1 ρ⟩)
        (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) k) (Span n) (fun i => ⟨⟨PUnit.unit, q19 i⟩, q17 i⟩) q22 q24 :);
        (Transfer.doneBase q16 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q28 :)
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q39 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
        have q38 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q12 (@Transfer.tr_std q9.stage ℕ 1) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat n 1) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q4 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q14 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q31 :);
        have q33 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q11) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) (point n k) (fun i => ⟨PUnit.unit, q4
        (q9.run i) + 1⟩) (fun i => ⟨min (q2 (q9.run i)) (q4 (q9.run i)), point._proof_1 ⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2 (q9.run i)⟩⟩) q15 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11 (point n k)) _ q33 :);
        have q35 := (Transfer.tr_eq _ _ (hval (point n k)) _ _ _ q34 (Rep.reidx q3 q9) :); have q37 := (Transfer.finish _ _ q35 (fun (q36 : ShelfModel.Sample) => q0 (q10 q36)) :); (Transfer.doneBase q9.stage _ q37 :) :);
        (Transfer.dischargeProof _ _ _ le _ q8 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :)
      exact Transfer.doneClose _ _ q43); clear n k le; intro k n le); exact min_eq_left le

variable (n : ℕˢ) [G.Small (Span n)] (f : ℕˢ → (V ⟶ₕ V))

open Classical in
/-- Difference from recurrence, lower unipotent. -/
def drive : (Πₕ _ : Span n, V) ⟶ₕ (Πₕ _ : Span n, V) :=
  pi (fun i =>
    eval (fun _ => V) i - if hval i = 0 then 0 else
      (f (hval i-1)).comp (eval (fun _ => V) (point n (hval i-1))))

set_option maxRecDepth 100000 in
theorem legal_drive : Legal (@drive G kx C) := by unfold drive; (set_option backward.isDefEq.respectTransparency false in
                                                                          let q6 := C.zoneSpace
                                                                          let q7 := Space.prod (internalSpace Dyn) (Space.prod q6 q6)
                                                                          let q12 := internalSpace Dyn
                                                                          let q135 := Space.hom (Space.hom q12 q6) q6
                                                                          let q138 := Space.hom (trivialSpace Unit) q135
                                                                          exact fun (q1 : Probe) => have q140 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q137 := (fun
                                                                            (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El (fixed ℕ)) (q11 : Plot q10) => have q134 := (fun (q13 : Probe)
                                                                            (q14 : NSA.Obj.El (Arr q13.obj q8.obj)) (q15 : ∀ (j : NSA.Obj.El q13.obj), Scale.Small G (Span (q10 (ieval q14 j)))) (q16 : Plot q15) => have q132 := (fun
                                                                            (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q13.obj)) (q19 : (j : NSA.Obj.El q17.obj) → NSA.Obj.El (fixed ℕ) → Hom (q4 (ieval q9 (ieval q14 (ieval q18 j)))) (q4
                                                                            (ieval q9 (ieval q14 (ieval q18 j))))) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q17 :);
                                                                            have q24 := (fun (q22 : NSA.Obj.El q17.obj) => @instAddHy._proof_1 ℕ instAddNat (q10 (ieval q14 (ieval q18 q22))) 1 :); have q25 := (Plot.app
                                                                            (@legal_ieval_const q17.obj q13.obj q18 q17) (plot_id q17) :); have q26 := (Plot.app (@legal_ieval_const q13.obj q8.obj q14 q17) q25 :);
                                                                            have q27 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q21 (Plot.app (Plot.asLegal q11 q17) q26) :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                            (fixed ℕ)) 1 q17 :); have q29 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q27 q28) :);
                                                                            have q30 := (Transfer.Prog.plot_readType _ (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q21 q29) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _
                                                                            (@legal_pi G kx C q17) (fun i => Span (q10 (ieval q14 (ieval q18 i)))) q30 :); have q33 := (fun (q32 : NSA.Obj.El q17.obj) => q15 (ieval q18 q32) :);
                                                                            have q34 := (@Plot.app _ _ _ _ _ _ _ _ q31 q33 (@plot_proof q17 _ q33) :); have q35 := (@Plot.app _ _ _ _ _ _ _ _ (@Obj.legal_pi G kx C q17) (fun i => Span (q10
                                                                            (ieval q14 (ieval q18 i)))) q30 :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ q35 q33 (@plot_proof q17 _ q33) :); have q45 := (fun (q37 : Probe) (q38 : NSA.Obj.El
                                                                            (Arr q37.obj q17.obj)) (q39 : (j : NSA.Obj.El q37.obj) → NSA.Obj.El (Span (q10 (ieval q14 (ieval q18 (ieval q38 j)))))) (q40 : Plot q39) => have q41 := (Plot.app
                                                                            (@legal_ieval_const q37.obj q17.obj q38 q37) (plot_id q37) :); have q42 := (Plot.app (@legal_ieval_const q17.obj q13.obj q18 q37) q41 :); have q43 := (Plot.app
                                                                            (@legal_ieval_const q13.obj q8.obj q14 q37) q42 :); have q44 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q37) q43 :); (Plot.app
                                                                            (Plot.asLegal q5 q37) q44 :) :); have q46 := (@plot_fun q17 (fun i => NSA.Obj.El (Span (q10 (ieval q14 (ieval q18 i))))) (fun i x => HX.Obj C) q12 q7 (fun i =>
                                                                            instLawElInternalSpaceDyn (Span (q10 (ieval q14 (ieval q18 i))))) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => q4 (ieval q9 (ieval q14
                                                                            (ieval q18 i)))) q45 :); have q128 := (fun (q123 : Probe) (q124 : NSA.Obj.El (Arr q123.obj q17.obj)) (q125 : (j : NSA.Obj.El q123.obj) → NSA.Obj.El (Span (q10
                                                                            (ieval q14 (ieval q18 (ieval q124 j)))))) (q126 : NSA.Obj.El q123.obj) => @instSubHy._proof_1 ℕ instSubNat (hval (q125 q126)) 1 :);
                                                                            have q129 : (∀ (q47 : Probe) (q48 : NSA.Obj.El (Arr q47.obj q17.obj)) (q49 : (j : NSA.Obj.El q47.obj) → NSA.Obj.El (Span (q10 (ieval q14 (ieval q18
                                                                              (ieval q48 j)))))), Plot q49 → Plot fun i => eval (fun i_1 => q4 (ieval q9 (ieval q14 (ieval q18 (ieval q48 i))))) (q49 i) - if hval (q49 i) = 0 then 0 else comp
                                                                              (q19 (ieval q48 i) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                                                              (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval (q49 i))) 1) (fixed ℕ) ((fun i => q128 q47 q48 q49 i) i))) (eval
                                                                              (fun i_1 => q4 (ieval q9 (ieval q14 (ieval q18 (ieval q48 i))))) (point (q10 (ieval q14 (ieval q18 (ieval q48 i)))) (hval (q49 i) - 1)))) := (fun (q47 : Probe)
                                                                            (q48 : NSA.Obj.El (Arr q47.obj q17.obj)) (q49 : (j : NSA.Obj.El q47.obj) → NSA.Obj.El (Span (q10 (ieval q14 (ieval q18 (ieval q48 j)))))) (q50 : Plot q49) =>
                                                                            have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q47 :); have q54 := (fun (q52 : NSA.Obj.El q47.obj) =>
                                                                            @instAddHy._proof_1 ℕ instAddNat (q10 (ieval q14 (ieval q18 (ieval q48 q52)))) 1 :); have q55 := (Plot.app (@legal_ieval_const q47.obj q17.obj q48 q47)
                                                                            (plot_id q47) :); have q56 := (Plot.app (@legal_ieval_const q17.obj q13.obj q18 q47) q55 :); have q57 := (Plot.app
                                                                            (@legal_ieval_const q13.obj q8.obj q14 q47) q56 :); have q58 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q51 (Plot.app (Plot.asLegal q11 q47) q57) :);
                                                                            have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q47 :); have q60 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 (Transfer.Prog.plot_push _ (fun ρ =>
                                                                            ℕ) q58 q59) :); have q61 := (Transfer.Prog.plot_readType _ (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q51 q60) :); let q62 := (fun i => Span (q10
                                                                            (ieval q14 (ieval q18 (ieval q48 i)))) :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ (@Obj.legal_pi G kx C q47) q62 q61 :); have q65 := (fun
                                                                            (q64 : NSA.Obj.El q47.obj) => q15 (ieval q18 (ieval q48 q64)) :); have q66 := (@Plot.app _ _ _ _ _ _ _ _ q63 q65 (@plot_proof q47 _ q65) :); have q76 := (fun
                                                                            (q67 : Probe) (q68 : NSA.Obj.El (Arr q67.obj q47.obj)) (q69 : (j : NSA.Obj.El q67.obj) → NSA.Obj.El (Span (q10 (ieval q14 (ieval q18 (ieval q48 (ieval q68 j)))))))
                                                                            (q70 : Plot q69) => have q71 := (Plot.app (@legal_ieval_const q67.obj q47.obj q68 q67) (plot_id q67) :); have q72 := (Plot.app
                                                                            (@legal_ieval_const q47.obj q17.obj q48 q67) q71 :); have q73 := (Plot.app (@legal_ieval_const q17.obj q13.obj q18 q67) q72 :); have q74 := (Plot.app
                                                                            (@legal_ieval_const q13.obj q8.obj q14 q67) q73 :); have q75 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q67) q74 :); (Plot.app
                                                                            (Plot.asLegal q5 q67) q75 :) :); have q77 := (@plot_fun q47 (fun i => NSA.Obj.El (Span (q10 (ieval q14 (ieval q18 (ieval q48 i)))))) (fun i x => HX.Obj C) q12 q7
                                                                            (fun i => instLawElInternalSpaceDyn (Span (q10 (ieval q14 (ieval q18 (ieval q48 i)))))) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => q4 (ieval q9
                                                                            (ieval q14 (ieval q18 (ieval q48 i))))) q76 :); have q78 := (Plot.app (@legal_sub G kx C q47) (Plot.app q66 q77) :); have q79 := (Plot.app
                                                                            (@legal_ieval_const q8.obj q2.obj q9 q47) q57 :); have q80 := (Plot.app q78 (Plot.app (Plot.asLegal q5 q47) q79) :); have q81 := (@Plot.app _ _ _ _ _ _ _ _
                                                                            (@legal_eval G kx C q47) q62 q61 :); have q82 := (@Plot.app _ _ _ _ _ _ _ _ q81 q65 (@plot_proof q47 _ q65) :); have q83 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                            (GermKit.U.standard Type)) (fixed ℕ) q47 :); have q86 := (fun (q84 : NSA.Obj.El q47.obj) => @hval._proof_1 (q10 (ieval q14 (ieval q18 (ieval q48 q84))) + 1)
                                                                            (q49 q84) :); have q87 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 (@Transfer.Prog.plot_push q47 _ _ _ _ q49 (Transfer.Prog.plot_push _ (fun ρ =>
                                                                            ℕ) q51 q60) q50) :); have q88 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q47) q83) (fun i => hval (q49 i)) q87 :); have q89 := (@legal_auto _ _ _
                                                                            (NSA.instAllLegalEl (fixed ℕ)) 0 q47 :); have q90 := (Plot.app (@legal_zero G kx C q47) (Plot.app q66 q77) :); have q91 := (Plot.app q90 (Plot.app
                                                                            (Plot.asLegal q5 q47) q79) :); have q92 := (Plot.app (@legal_comp G kx C q47) (Plot.app q66 q77) :); have q93 := (Plot.app q92 (Plot.app
                                                                            (Plot.asLegal q5 q47) q79) :); have q94 := (Plot.app q93 (Plot.app (Plot.asLegal q5 q47) q79) :); have q97 := (fun (q95 : NSA.Obj.El q47.obj) =>
                                                                            @instSubHy._proof_1 ℕ instSubNat (hval (q49 q95)) 1 :); have q98 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q97 (@Transfer.Prog.plot_push q47 _ _ _ _ _
                                                                            (@Transfer.Prog.plot_push q47 (PUnit.{1}) _ _ _ _ q51 q87) q59) :); have q99 := (Plot.app (Plot.app (Plot.asLegal q20 q47) q55) q98 :);
                                                                            have q118 : (∀ (q100 : NSA.Obj.El q47.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.fst.snd + 1)) (fun ρ =>
                                                                              ⟨min ρ.snd ρ.fst.snd, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                              (fixed ℕ) Transfer.Prog.empty (q10 (ieval q14 (ieval q18 (ieval q48 q100))))) (hval (q49 q100) - 1)) (Span (q10 (ieval q14 (ieval q18
                                                                              (ieval q48 q100)))))) := (fun (q100 : NSA.Obj.El q47.obj) => let q104 := (q10 (ieval q14 (ieval q18 (ieval q48 q100))) :); have q117 := (fun
                                                                            (q101 : ShelfModel.Stage) => have q115 := (fun (q102 : ShelfModel.Sample → ℕ) (q103 : Rep q101 (hval (q49 q100) - 1) q102) => have q113 := (fun
                                                                            (q105 : ShelfModel.Sample → ℕ) (q106 : Rep q101 q104 q105) => have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q104 1) _
                                                                            (@Transfer.Prog.models_push q101 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q101 (PUnit.{1}) _ _ _ q104 _ q105 (@Transfer.Prog.models_empty q101) q106)
                                                                            (@Transfer.tr_std q101 ℕ _)) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q104 + 1) _ (fun i => q105 i + 1)
                                                                            (@Transfer.Prog.models_empty q101) q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _
                                                                            (fun ρ => ℕ) (fixed ℕ) _ q104 _ q105 (@Transfer.Prog.models_empty q101) q106 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval
                                                                            (q49 q100) - 1) _ q102 q110 q103 :); have q112 := (@Transfer.Prog.fits q101 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
                                                                            ⟨min ρ.2 ρ.1.2, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                            (fixed ℕ) Transfer.Prog.empty q104) (hval (q49 q100) - 1)) (Span q104) (fun i => ⟨⟨PUnit.unit, q105 i⟩, q102 i⟩) q111 q109 :); (Transfer.doneBase q101 _ q112 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 Type ℕ) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 Type ℕ) q115 :) :);
                                                                            (Transfer.doneClose _ _ q117 :) :); have q119 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q118 (@Transfer.Prog.plot_push q47 _ _ _ _ _ q58 q98) :);
                                                                            have q120 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q82 q77) (fun i => point (q10 (ieval q14 (ieval q18 (ieval q48 i)))) (hval (q49 i) - 1)) q119 :);
                                                                            have q121 := (plot_ite (Plot.app q88 q89) q91 (Plot.app (Plot.app q94 q99) q120) :); (Plot.app (Plot.app q80 (Plot.app (Plot.app q82 q77) q50)) q121 :) :);
                                                                            have q130 := (@plot_fun q17 (fun i => NSA.Obj.El (Span (q10 (ieval q14 (ieval q18 i))))) (fun (i : NSA.Obj.El q17.obj) (x : NSA.Obj.El (Span (q10 (ieval q14
                                                                            (ieval q18 i))))) => Hom (Obj.pi fun (i_1 : NSA.Obj.El (Span (q10 (ieval q14 (ieval q18 i))))) => q4 (ieval q9 (ieval q14 (ieval q18 i)))) (q4 (ieval q9 (ieval q14
                                                                            (ieval q18 i))))) q12 q6 (fun i => instLawElInternalSpaceDyn (Span (q10 (ieval q14 (ieval q18 i))))) (fun i x => instLawZoneSpace) (fun i i_1 => eval (fun x => q4
                                                                            (ieval q9 (ieval q14 (ieval q18 i)))) i_1 - if hval i_1 = 0 then 0 else comp (q19 i (hval i_1 - 1)) (eval (fun x => q4 (ieval q9 (ieval q14 (ieval q18 i)))) (point
                                                                            (q10 (ieval q14 (ieval q18 i))) (hval i_1 - 1)))) q129 :); (Plot.app (Plot.app (Plot.app q34 (Plot.app q36 q46)) q46) q130 :) :); (@plot_fun q13 (fun i =>
                                                                            NSA.Obj.El (fixed ℕ) → Hom (q4 (ieval q9 (ieval q14 i))) (q4 (ieval q9 (ieval q14 i)))) (fun (i : NSA.Obj.El q13.obj) (x : NSA.Obj.El (fixed ℕ) → Hom (q4 (ieval q9
                                                                            (ieval q14 i))) (q4 (ieval q9 (ieval q14 i)))) => Hom (Obj.pi fun (x : NSA.Obj.El (Span (q10 (ieval q14 i)))) => q4 (ieval q9 (ieval q14 i))) (Obj.pi fun
                                                                            (i_1 : NSA.Obj.El (Span (q10 (ieval q14 i)))) => q4 (ieval q9 (ieval q14 i)))) (Space.hom q12 q6) q6 (fun i => instLawForallHom) (fun i x => instLawZoneSpace)
                                                                            (fun i f => pi fun i_1 => eval (fun x => q4 (ieval q9 (ieval q14 i))) i_1 - if hval i_1 = 0 then 0 else comp (f (hval i_1 - 1)) (eval (fun x => q4 (ieval q9
                                                                            (ieval q14 i))) (point (q10 (ieval q14 i)) (hval i_1 - 1)))) q132 :) :); (@plot_fun q8 (fun i => Scale.Small G (Span (q10 i))) (fun (i : NSA.Obj.El q8.obj)
                                                                            (x : Scale.Small G (Span (q10 i))) => (NSA.Obj.El (fixed ℕ) → Hom (q4 (ieval q9 i)) (q4 (ieval q9 i))) → Hom (Obj.pi fun (x : NSA.Obj.El (Span (q10 i))) => q4
                                                                            (ieval q9 i)) (Obj.pi fun (i_1 : NSA.Obj.El (Span (q10 i))) => q4 (ieval q9 i))) (trivialSpace Unit) q135 (fun i => instLawTrivialSpaceUnit (Scale.Small G (Span
                                                                            (q10 i)))) (fun i x => instLawForallHom) (fun i [Scale.Small G (Span (q10 i))] f => pi fun i_1 => eval (fun x => q4
                                                                            (ieval q9 i)) i_1 - if hval i_1 = 0 then 0 else comp (f (hval i_1 - 1)) (eval (fun x => q4 (ieval q9 i)) (point (q10 i) (hval i_1 - 1)))) q134 :) :); (@plot_fun q2
                                                                            (fun i => NSA.Obj.El (fixed ℕ)) (fun (i : NSA.Obj.El q2.obj) (x : NSA.Obj.El (fixed ℕ)) => [inst : Scale.Small G (Span x)] → (NSA.Obj.El (fixed ℕ) → Hom (q4 i)
                                                                            (q4 i)) → Hom (Obj.pi fun (x : NSA.Obj.El (Span x)) => q4 i) (Obj.pi fun (i_1 : NSA.Obj.El (Span x)) => q4 i)) q12 q138 (fun i => instLawElInternalSpaceDyn
                                                                            (fixed ℕ)) (fun i x => instLawForallHom) (fun i n [Scale.Small G (Span n)] f => pi fun i_1 => eval (fun x => q4 i) i_1 - if hval i_1 = 0 then 0 else comp (f
                                                                            (hval i_1 - 1)) (eval (fun x => q4 i) (point n (hval i_1 - 1)))) q137 :) :);
                                                                            (@plot_fun q1 (fun i => HX.Obj C) (fun (i : NSA.Obj.El q1.obj) (x : HX.Obj C) => (n : NSA.Obj.El (fixed ℕ)) → [inst : Scale.Small G (Span n)] → (NSA.Obj.El
                                                                               (fixed ℕ) → Hom x x) → Hom (Obj.pi fun (x_1 : NSA.Obj.El (Span n)) => x) (Obj.pi fun (i : NSA.Obj.El (Span n)) => x)) q7 (Space.hom q12 q138) (fun i =>
                                                                               instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} n [Scale.Small G (Span n)] f => pi fun i => eval (fun x =>
                                                                               V) i - if hval i = 0 then 0 else comp (f (hval i - 1)) (eval (fun x => V) (point n (hval i - 1)))) q140 :))

variable (hf : Legal f)
include hf

set_option maxRecDepth 100000 in
theorem eval_zero (x : ((Πₕ _ : Span n, V)).El ⊤) :
    (drive n f x).eval (point n 0) = x.eval (point n 0) := by
  rw [drive,eval_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hf := by (set_option backward.isDefEq.respectTransparency false in
                                                                                                rename_i qi1
                                                                                                let q5 := Span n
                                                                                                have q24 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                                                have q29 := @instAllLegal G kx C (Obj.pi fun (i : NSA.Obj.El q5) => V) V
                                                                                                exact fun (q1 : Probe) => have q62 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5)
                                                                                                  (q6 : Plot q4) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Obj.pi fun (i : NSA.Obj.El q5) => V) q2 :);
                                                                                                  have q8 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q2 :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                                  (GermKit.U.standard Type)) q5 q2 :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q2.obj) => qi1) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                                  (Plot.app (@legal_eval G kx C q2) q9) (fun (q10 : NSA.Obj.El q2.obj) => qi1) q11 :); have q18 := (fun (q13 : Probe) (q14 : NSA.Obj.El
                                                                                                  (Arr q13.obj q2.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El q5) (q16 : Plot q15) => @legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :);
                                                                                                  have q19 := (@plot_fun q2 (fun i => NSA.Obj.El q5) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                                  (Space.prod.{2, 2} (@zoneSpace G kx C) (@zoneSpace G kx C))) (fun i => instLawElInternalSpaceDyn q5) (fun i x =>
                                                                                                  instLawProdInternalSpaceDynZoneSpace) (fun i x => V) q18 :); have q20 := (Plot.app (Plot.app (Plot.app (@legal_sub G kx C q2) q7) q8)
                                                                                                  (Plot.app (Plot.app q12 q19) q6) :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (fixed ℕ) q2 :);
                                                                                                  have q23 := (fun (q22 : NSA.Obj.El q2.obj) => @hval._proof_1 (n + 1) (q4 q22) :); have q25 := (@legal_auto _ _ _ q24
                                                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + 1)) q2 :); have q26 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                                  Fin ρ.2) q25 q6 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q2) q21) (fun i => hval (q4 i))
                                                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q26) :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q2 :);
                                                                                                  have q30 := (Plot.app (Plot.app (@legal_comp G kx C q2) q7) q8 :); have q33 := (fun (q31 : NSA.Obj.El q2.obj) =>
                                                                                                  @instSubHy._proof_1 ℕ instSubNat (hval (q4 q31)) 1 :); have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                                                  (Option Unit))) Transfer.Prog.empty q2 :); have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q4 i)) q34
                                                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q26) :); have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q2 :);
                                                                                                  have q37 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q35 q36) :); have q38 := (Plot.app
                                                                                                  (Plot.app q30 q8) (Plot.app (hf q2) q37) :); have q57 := (fun (q39 : NSA.Obj.El q2.obj) => have q56 := (fun (q40 : ShelfModel.Stage) =>
                                                                                                  have q54 := (fun (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q40 (hval (q4 q39) - 1) q41) => have q52 := (fun (q43 : ShelfModel.Sample → ℕ)
                                                                                                  (q44 : Rep q40 n q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q43 (@Transfer.Prog.models_empty q40) q44 :);
                                                                                                  have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (q4 q39) - 1) _ q41 q45 q42 :);
                                                                                                  have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q45 (@Transfer.tr_std q40 ℕ 1) :);
                                                                                                  have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q47 :); have q49 := (Transfer.Prog.models_push _
                                                                                                  (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q43 i + 1) (@Transfer.Prog.models_empty q40) q48 :); have q50 := (Transfer.Prog.rep_readType _
                                                                                                  (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q40 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
                                                                                                  ⟨min ρ.2 ρ.1.2, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                                                  (fixed ℕ) Transfer.Prog.empty n) (hval (q4 q39) - 1)) q5 (fun i => ⟨⟨PUnit.unit, q43 i⟩, q41 i⟩) q46 q50 :);
                                                                                                  (Transfer.doneBase q40 _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℕ) q52 :) :);
                                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℕ) q54 :) :); (Transfer.doneClose _ _ q56 :) :);
                                                                                                  have q58 := (@legal_auto _ _ _ q24 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q2 :);
                                                                                                  have q59 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q58 q37) :);
                                                                                                  have q60 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q12 q19) (fun i => point n (hval (q4 i) - 1)) q59 :); have q61 := (plot_ite
                                                                                                  (Plot.app q27 q28) (@legal_auto _ _ _ q29 0 q2) (Plot.app q38 q60) :); (Plot.app q20 q61 :) :);
                                                                                                  (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun (i : NSA.Obj.El q1.obj) (x : NSA.Obj.El q5) => Hom (Obj.pi fun (i : NSA.Obj.El q5) => V) V)
                                                                                                     (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn q5) (fun i x => instLawZoneSpace) (fun i i_1 => eval (fun x =>
                                                                                                     V) i_1 - if hval i_1 = 0 then 0 else comp (f (hval i_1 - 1)) (eval (fun x => V) (point n (hval i_1 - 1)))) q62 :))),if_pos (
                            val_point (by (suffices q0 : ∀ (n : ℕ), 0 ≤ n from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                                have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _
                                                (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                              exact Transfer.doneClose _ _ q11); rename_i qc0; clear n qc0 eval_zero x; intro n); omega))]
  simp

set_option maxRecDepth 100000 in
theorem eval_succ (x : ((Πₕ _ : Span n, V)).El ⊤) (k) (hk : k < n) :
    (drive n f x).eval (point n (k+1)) =
      x.eval (point n (k+1)) - f k (x.eval (point n k)) := by
  rw [drive,eval_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hf := by (set_option backward.isDefEq.respectTransparency false in
                                                                                                rename_i qi1
                                                                                                let q5 := Span n
                                                                                                have q24 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                                                have q29 := @instAllLegal G kx C (Obj.pi fun (i : NSA.Obj.El q5) => V) V
                                                                                                exact fun (q1 : Probe) => have q62 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5)
                                                                                                  (q6 : Plot q4) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Obj.pi fun (i : NSA.Obj.El q5) => V) q2 :);
                                                                                                  have q8 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q2 :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                                  (GermKit.U.standard Type)) q5 q2 :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q2.obj) => qi1) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                                  (Plot.app (@legal_eval G kx C q2) q9) (fun (q10 : NSA.Obj.El q2.obj) => qi1) q11 :); have q18 := (fun (q13 : Probe) (q14 : NSA.Obj.El
                                                                                                  (Arr q13.obj q2.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El q5) (q16 : Plot q15) => @legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :);
                                                                                                  have q19 := (@plot_fun q2 (fun i => NSA.Obj.El q5) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                                  (Space.prod.{2, 2} (@zoneSpace G kx C) (@zoneSpace G kx C))) (fun i => instLawElInternalSpaceDyn q5) (fun i x =>
                                                                                                  instLawProdInternalSpaceDynZoneSpace) (fun i x => V) q18 :); have q20 := (Plot.app (Plot.app (Plot.app (@legal_sub G kx C q2) q7) q8)
                                                                                                  (Plot.app (Plot.app q12 q19) q6) :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (fixed ℕ) q2 :);
                                                                                                  have q23 := (fun (q22 : NSA.Obj.El q2.obj) => @hval._proof_1 (n + 1) (q4 q22) :); have q25 := (@legal_auto _ _ _ q24
                                                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + 1)) q2 :); have q26 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                                  Fin ρ.2) q25 q6 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q2) q21) (fun i => hval (q4 i))
                                                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q26) :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q2 :);
                                                                                                  have q30 := (Plot.app (Plot.app (@legal_comp G kx C q2) q7) q8 :); have q33 := (fun (q31 : NSA.Obj.El q2.obj) =>
                                                                                                  @instSubHy._proof_1 ℕ instSubNat (hval (q4 q31)) 1 :); have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                                                  (Option Unit))) Transfer.Prog.empty q2 :); have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q4 i)) q34
                                                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q26) :); have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q2 :);
                                                                                                  have q37 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q35 q36) :); have q38 := (Plot.app
                                                                                                  (Plot.app q30 q8) (Plot.app (hf q2) q37) :); have q57 := (fun (q39 : NSA.Obj.El q2.obj) => have q56 := (fun (q40 : ShelfModel.Stage) =>
                                                                                                  have q54 := (fun (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q40 (hval (q4 q39) - 1) q41) => have q52 := (fun (q43 : ShelfModel.Sample → ℕ)
                                                                                                  (q44 : Rep q40 n q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q43 (@Transfer.Prog.models_empty q40) q44 :);
                                                                                                  have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (q4 q39) - 1) _ q41 q45 q42 :);
                                                                                                  have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q45 (@Transfer.tr_std q40 ℕ 1) :);
                                                                                                  have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q47 :); have q49 := (Transfer.Prog.models_push _
                                                                                                  (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q43 i + 1) (@Transfer.Prog.models_empty q40) q48 :); have q50 := (Transfer.Prog.rep_readType _
                                                                                                  (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q40 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
                                                                                                  ⟨min ρ.2 ρ.1.2, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                                                  (fixed ℕ) Transfer.Prog.empty n) (hval (q4 q39) - 1)) q5 (fun i => ⟨⟨PUnit.unit, q43 i⟩, q41 i⟩) q46 q50 :);
                                                                                                  (Transfer.doneBase q40 _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℕ) q52 :) :);
                                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℕ) q54 :) :); (Transfer.doneClose _ _ q56 :) :);
                                                                                                  have q58 := (@legal_auto _ _ _ q24 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q2 :);
                                                                                                  have q59 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q58 q37) :);
                                                                                                  have q60 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q12 q19) (fun i => point n (hval (q4 i) - 1)) q59 :); have q61 := (plot_ite
                                                                                                  (Plot.app q27 q28) (@legal_auto _ _ _ q29 0 q2) (Plot.app q38 q60) :); (Plot.app q20 q61 :) :);
                                                                                                  (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun (i : NSA.Obj.El q1.obj) (x : NSA.Obj.El q5) => Hom (Obj.pi fun (i : NSA.Obj.El q5) => V) V)
                                                                                                     (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn q5) (fun i x => instLawZoneSpace) (fun i i_1 => eval (fun x =>
                                                                                                     V) i_1 - if hval i_1 = 0 then 0 else comp (f (hval i_1 - 1)) (eval (fun x => V) (point n (hval i_1 - 1)))) q62 :))),val_point (by 
                                  (suffices q0 : ∀ (k n : ℕ), k < n → k + 1 ≤ n from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                                        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _
                                        (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q12 :);
                                        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _
                                        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (fun
                                        (q17 : ShelfModel.Sample) => q0 _ _ (q10 q17) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q16 q18) :) :); (Transfer.dischargeProof _ _ _ hk _ q8 q20 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                      exact Transfer.doneClose _ _ q25); rename_i qc0; clear n qc0 eval_succ x k hk; intro k n hk); omega),
    if_neg (by (suffices q0 : ∀ (k : ℕ), ¬k + 1 = 0 from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@instAddHy._proof_1 ℕ instAddNat k 1) _ q5 :); have q7 := (Transfer.tr_eq _ _ _ _ _ _ q6 (@Transfer.tr_std q1 ℕ 0) :); have q9 := (Transfer.finish _ _ (Transfer.tr_not _ _ q7) (fun (q8 : ShelfModel.Sample) => q0
                     (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                   exact Transfer.doneClose _ _ q12); clear k hk; intro k); omega), show k+1-1=k by (suffices q0 : ∀ (k : ℕ), k + 1 - 1 = k from (by
                                                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                                                        have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) =>
                                                                                                          have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                          have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                                                                                          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q5 :); have q7 := (Transfer.Prog.models_push _
                                                                                                          (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _
                                                                                                          (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                          (@instSubHy._proof_1 ℕ instSubNat (k + 1) 1) _ q8 :); have q11 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q9 q3) (fun
                                                                                                          (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :);
                                                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                                                                                                        exact Transfer.doneClose _ _ q14); clear k hk; intro k); omega]
  simp

set_option maxRecDepth 100000 in
theorem col (i j : Span n) (le : hval i ≤ hval j) (x : V.El ⊤) :
    (drive n f (single (fun _ => V) j x)).eval i =
      (single (fun _ => V) j x).eval i := by
  rw [drive, eval_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hf := by (set_option backward.isDefEq.respectTransparency false in
                                                                                                 rename_i qi1
                                                                                                 let q5 := Span n
                                                                                                 have q24 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                                                 have q29 := @instAllLegal G kx C (Obj.pi fun (i : NSA.Obj.El q5) => V) V
                                                                                                 exact fun (q1 : Probe) => have q62 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5)
                                                                                                   (q6 : Plot q4) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Obj.pi fun (i : NSA.Obj.El q5) => V) q2 :);
                                                                                                   have q8 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q2 :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                                   (GermKit.U.standard Type)) q5 q2 :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q2.obj) => qi1) :);
                                                                                                   have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_eval G kx C q2) q9) (fun (q10 : NSA.Obj.El q2.obj) => qi1) q11 :); have q18 := (fun
                                                                                                   (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q2.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El q5) (q16 : Plot q15) => @legal_auto _ _ _
                                                                                                   (@Obj.instAllLegal G kx C) V q13 :); have q19 := (@plot_fun q2 (fun i => NSA.Obj.El q5) (fun i x => HX.Obj C) (internalSpace Dyn)
                                                                                                   (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G kx C) (@zoneSpace G kx C))) (fun i =>
                                                                                                   instLawElInternalSpaceDyn q5) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => V) q18 :); have q20 := (Plot.app (Plot.app
                                                                                                   (Plot.app (@legal_sub G kx C q2) q7) q8) (Plot.app (Plot.app q12 q19) q6) :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                                   (GermKit.U.standard Type)) (fixed ℕ) q2 :); have q23 := (fun (q22 : NSA.Obj.El q2.obj) => @hval._proof_1 (n + 1) (q4 q22) :);
                                                                                                   have q25 := (@legal_auto _ _ _ q24 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + 1)) q2 :);
                                                                                                   have q26 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q25 q6 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                                                   (legal_internal_eq q2) q21) (fun i => hval (q4 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q26) :); have q28 := (@legal_auto _ _ _
                                                                                                   (NSA.instAllLegalEl (fixed ℕ)) 0 q2 :); have q30 := (Plot.app (Plot.app (@legal_comp G kx C q2) q7) q8 :); have q33 := (fun
                                                                                                   (q31 : NSA.Obj.El q2.obj) => @instSubHy._proof_1 ℕ instSubNat (hval (q4 q31)) 1 :); have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                                                   (Option Unit))) Transfer.Prog.empty q2 :); have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q4 i)) q34
                                                                                                   (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q26) :); have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q2 :);
                                                                                                   have q37 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q35 q36) :); have q38 := (Plot.app
                                                                                                   (Plot.app q30 q8) (Plot.app (hf q2) q37) :); have q57 := (fun (q39 : NSA.Obj.El q2.obj) => have q56 := (fun (q40 : ShelfModel.Stage) =>
                                                                                                   have q54 := (fun (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q40 (hval (q4 q39) - 1) q41) => have q52 := (fun (q43 : ShelfModel.Sample → ℕ)
                                                                                                   (q44 : Rep q40 n q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q43 (@Transfer.Prog.models_empty q40) q44 :);
                                                                                                   have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (q4 q39) - 1) _ q41 q45 q42 :);
                                                                                                   have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q45 (@Transfer.tr_std q40 ℕ 1) :);
                                                                                                   have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q47 :); have q49 := (Transfer.Prog.models_push _
                                                                                                   (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q43 i + 1) (@Transfer.Prog.models_empty q40) q48 :); have q50 := (Transfer.Prog.rep_readType _
                                                                                                   (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q40 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
                                                                                                   ⟨min ρ.2 ρ.1.2, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                   ℕ) (fixed ℕ) Transfer.Prog.empty n) (hval (q4 q39) - 1)) q5 (fun i => ⟨⟨PUnit.unit, q43 i⟩, q41 i⟩) q46 q50 :);
                                                                                                   (Transfer.doneBase q40 _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℕ) q52 :) :);
                                                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℕ) q54 :) :); (Transfer.doneClose _ _ q56 :) :);
                                                                                                   have q58 := (@legal_auto _ _ _ q24 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q2 :);
                                                                                                   have q59 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q58 q37) :);
                                                                                                   have q60 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q12 q19) (fun i => point n (hval (q4 i) - 1)) q59 :); have q61 := (plot_ite
                                                                                                   (Plot.app q27 q28) (@legal_auto _ _ _ q29 0 q2) (Plot.app q38 q60) :); (Plot.app q20 q61 :) :);
                                                                                                   (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun (i : NSA.Obj.El q1.obj) (x : NSA.Obj.El q5) => Hom (Obj.pi fun (i : NSA.Obj.El q5) => V) V)
                                                                                                      (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn q5) (fun i x => instLawZoneSpace) (fun i i_1 => eval (fun x =>
                                                                                                      V) i_1 - if hval i_1 = 0 then 0 else comp (f (hval i_1 - 1)) (eval (fun x => V) (point n (hval i_1 - 1)))) q62 :)))]
  split
  · simp
  · next hi =>
    have e : point n (hval i-1) ≠ j := by
      (suffices q0 : ∀ (n : ℕ) (i : Fin (n + 1)), ¬i.val = 0 → ∀ (j : Fin (n + 1)), i.val ≤ j.val → ¬⟨min (i.val - 1) n, point._proof_1 ⟨⟨PUnit.unit, n⟩, i.val - 1⟩⟩ = j from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := n + 1
          let q44 := hval i - 1
          have q56 := fun (q41 : ShelfModel.Stage) => have q54 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q41 q44 q42) => have q52 := (fun (q45 : ShelfModel.Sample → ℕ) (q46 : Rep q41 n q45) => have q47 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ n _ q45 (@Transfer.Prog.models_empty q41) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q44 _ q42 q47 q43 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q7 _ (fun i => q45 i + 1) (@Transfer.Prog.models_empty q41) (@Transfer.Prog.rep_read q41 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push q41 _ _ _ _ _ _ _ q47
            (@Transfer.tr_std q41 ℕ _))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q41 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
            ⟨min ρ.2 ρ.1.2, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q44) (Span n) (fun i =>
            ⟨⟨PUnit.unit, q45 i⟩, q42 i⟩) q48 q50 :); (Transfer.doneBase q41 _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℕ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℕ) q54 :)
          have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :);
            have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q76 := (fun
            (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i) + 1)) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q10.run i))
            (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q13 (@Transfer.tr_std q10.stage ℕ 1) :);
            have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run i) + 1)
            (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ i _ q11 q16 q12 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 i) _ q17 :);
            have q19 := (Transfer.tr_eq _ _ (hval i) _ _ _ q18 (@Transfer.tr_std q10.stage ℕ 0) :); have q74 := (fun (q20 : Reidx q10.stage) (q21 : ∀ (i : ShelfModel.Sample), ¬(q11 (q20.run i)).val = 0) =>
            have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q20.stage)
            (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q10) q20)) (@Transfer.tr_std _ ℕ _)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run (q20.run i)) + 1)
            (@Transfer.Prog.models_empty q20.stage) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q73 := (fun (q25 : Reidx q20.stage) (q26 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q20.run
            (q25.run i))) + 1)) (q27 : Rep q25.stage j q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q10.run (q20.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q10) q20) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q28 (@Transfer.tr_std q25.stage ℕ 1) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℕ instAddNat n 1) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run (q20.run (q25.run i))) + 1) (@Transfer.Prog.models_empty q25.stage) q30 :);
            have q32 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ i _ (fun i => q11 (q20.run (q25.run i))) q31 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q11 q12 q20) q25) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hval._proof_1 q7 i) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q11 (q20.run (q25.run i))).val) (@Transfer.Prog.models_empty q25.stage) q33 :);
            have q35 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ j _ q26 q31 q27 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 j) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ (hval j) _ (fun i => (q26 i).val) q34 q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q72 := (fun (q39 : Reidx q25.stage) (q40 : ∀ (i : ShelfModel.Sample), (q11 (q20.run
            (q25.run (q39.run i)))).val ≤ (q26 (q39.run i)).val) => have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q25) q39)) (@Transfer.tr_std _ ℕ _)) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q7 _ (fun i => q2 (q10.run (q20.run (q25.run (q39.run i)))) + 1) (@Transfer.Prog.models_empty q39.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ i _ (fun i => q11 (q20.run
            (q25.run (q39.run i)))) q58 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q11 q12 q20) q25) q39) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 i) _ q59 :);
            have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q11 (q20.run (q25.run (q39.run i)))).val) (@Transfer.Prog.models_empty q39.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
            ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q61 (@Transfer.tr_std q39.stage ℕ 1) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat (hval i) 1) _ q62 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q10) q20) q25) q39 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q10.run (q20.run (q25.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q64 :);
            have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q44 _ (fun i => (q11 (q20.run (q25.run (q39.run i)))).val - 1) q65 q63 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q66 :);
            have q68 := (Transfer.tr_eq _ _ (point n q44) _ _ _ q67 (@Rep.reidx _ _ _ j q26 q27 q39) :); have q70 := (fun (q69 : ShelfModel.Sample) => q0 _ _ (q21 (q25.run (q39.run q69))) _ (q40 q69) :); have q71 := (Transfer.finish _ _
            (Transfer.tr_not _ _ q68) q70 :); (Transfer.doneBase q39.stage _ q71 :) :); (Transfer.dischargeProof _ _ _ le _ q38 q72 :) :); (Transfer.discharge _ _ (Span n) _ _ q24 q73 :) :); (Transfer.dischargeProof _ _ _ hi _
            (Transfer.tr_not _ _ q19) q74 :) :); (Transfer.discharge _ _ (Span n) _ _ q9 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :)
          exact Transfer.doneClose _ _ q79); rename_i qc0; clear n qc0 col i j le hi; intro n i hi j le)
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [sub_apply,comp_apply,eval_apply,eval_apply, eval_single_of_ne (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) e]; simp

theorem bij : (drive n f).Bijective := by
  refine bijective_of_lower (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J)
    (hw := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
    (n + 1)) J) a)))) _ (fun i => hval i) ?_ ?_
  · intro i
    apply injective_iff.mpr
    intro x
    rw [comp_apply,comp_apply,eval_apply,col n f hf i i le_rfl, eval_single_self (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J)]
    exact fun h => h
  · intro i j ne h
    ext x
    have le : hval i ≤ hval j := by (suffices q0 : ∀ (n : ℕ) (i j : Fin (n + OfNat.ofNat (nat_lit 1))), LE.le (α := ℝ) (Nat.cast i.val) (Nat.cast j.val) → i.val ≤ j.val from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        let q7 := n + 1
                                        have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1)
                                          (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q50 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2
                                          (q10.run i) + 1)) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                          (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q13 (@Transfer.tr_std q10.stage ℕ 1) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@instAddHy._proof_1 ℕ instAddNat n 1) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run i) + 1) (@Transfer.Prog.models_empty q10.stage) q15 :);
                                          have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q49 := (fun (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q18.run i)) + 1))
                                          (q20 : Rep q18.stage j q19) => have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                                          (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q10) q18)) (@Transfer.tr_std _ ℕ _)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                          (fixed ℕ) _ q7 _ (fun i => q2 (q10.run (q18.run i)) + 1) (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ i _ (fun i => q11
                                          (q18.run i)) q22 (Rep.reidx q12 q18) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 i) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _
                                          (fun i => (q11 (q18.run i)).val) (@Transfer.Prog.models_empty q18.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ q25 :);
                                          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval i)) _ (fun i => Nat.cast (q11 (q18.run i)).val) (@Transfer.Prog.models_empty q18.stage) q26 :);
                                          have q28 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ j _ q19 q22 q20 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 j) _ q28 :);
                                          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q19 i).val) (@Transfer.Prog.models_empty q18.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@hnatCast._proof_1 ℝ Real.instNatCast (hval j)) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval j)) _ (fun i => Nat.cast (q19 i).val) q27 q31 :);
                                          have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q48 := (fun (q34 : Reidx q18.stage) (q35 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (Fin.val (n := q2
                                          (q10.run (q18.run (q34.run i))) + OfNat.ofNat (nat_lit 1)) (q11 (q18.run (q34.run i))))) (Nat.cast (Fin.val (n := q2 (q10.run (q18.run (q34.run i))) + OfNat.ofNat (nat_lit 1)) (q19
                                          (q34.run i))))) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q10.run (q18.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx
                                          (Rep.reidx q3 q10) q18) q34) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q36 (@Transfer.tr_std q34.stage ℕ 1) :);
                                          have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run (q18.run
                                          (q34.run i))) + 1) (@Transfer.Prog.models_empty q34.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ i _ (fun i => q11 (q18.run (q34.run i))) q39
                                          (@Rep.reidx _ _ _ i _ (Rep.reidx q12 q18) q34) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 i) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                          (hval i) _ (fun i => (q11 (q18.run (q34.run i))).val) (@Transfer.Prog.models_empty q34.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q19
                                          (q34.run i)).val) q42 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hval._proof_1 q7 j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q39 (@Rep.reidx _ _ _ j q19 q20 q34))) :);
                                          have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q46 := (fun (q45 : ShelfModel.Sample) => q0 _ _ _ (q35 q45) :); (Transfer.doneBase q34.stage _
                                          (Transfer.finish _ _ q44 q46) :) :); (Transfer.dischargeProof _ _ _ h _ q33 q48 :) :); (Transfer.discharge _ _ (Span n) _ _ q17 q49 :) :); (Transfer.discharge _ _ (Span n) _ _ q9 q50 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :)
                                        exact Transfer.doneClose _ _ q53); rename_i qc0; clear n qc0 bij i j ne h; intro n i j h); exact_mod_cast h
    rw [comp_apply,comp_apply,eval_apply,col n f hf i j le, eval_single_of_ne (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) ne, zero_apply]

def path (hf : Legal f) (k : ℕˢ) : V ⟶ₕ V :=
  (eval (fun _ => V) (point n k)).comp
    (((drive n f).inv (bij n f hf)).comp (single (fun _ => V) (point n 0)))

omit hf in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_path : Legal (@path G kx C) := by unfold path; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q6 := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)
                                                                       let q11 := internalSpace Dyn
                                                                       let q20 := Space.hom q11 C.zoneSpace
                                                                       have q124 := @bij G kx C
                                                                       let q129 := Space.hom (trivialSpace Unit) q20
                                                                       let q132 := Space.hom q20 q129
                                                                       let q135 := Space.hom (trivialSpace Unit) q132
                                                                       exact fun (q1 : Probe) => have q137 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q134 := (fun
                                                                         (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (fixed ℕ)) (q10 : Plot q9) => have q131 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                         (Arr q12.obj q7.obj)) (q14 : ∀ (j : NSA.Obj.El q12.obj), Scale.Small G (Span (q9 (ieval q13 j)))) (q15 : Plot q14) => have q128 := (fun (q16 : Probe) (q17 : NSA.Obj.El
                                                                         (Arr q16.obj q12.obj)) (q18 : (j : NSA.Obj.El q16.obj) → NSA.Obj.El (fixed ℕ) → Hom (q4 (ieval q8 (ieval q13 (ieval q17 j)))) (q4 (ieval q8 (ieval q13
                                                                         (ieval q17 j))))) (q19 : Plot q18) => have q126 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q16.obj)) (q23 : ∀ (j : NSA.Obj.El q21.obj), Legal (q18
                                                                         (ieval q22 j))) (q24 : Plot q23) => have q122 := (fun (q118 : Probe) (q119 : NSA.Obj.El (Arr q118.obj q21.obj)) (q120 : NSA.Obj.El q118.obj) => @bij _ _ _ _ _ (q14
                                                                         (ieval q17 (ieval q22 (ieval q119 q120)))) _ (q23 (ieval q119 q120)) :);
                                                                         have q123 : (∀ (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q21.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El (fixed ℕ)), Plot q27 → Plot fun i => comp (eval
                                                                           (fun i_1 => q4 (ieval q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i)))))) (point (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))) (q27 i))) (comp (inv
                                                                           (drive (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))) (q18 (ieval q22 (ieval q26 i)))) ((fun i => q122 q25 q26 i) i)) (single (fun i_1 => q4 (ieval q8
                                                                           (ieval q13 (ieval q17 (ieval q22 (ieval q26 i)))))) (point (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))) 0)))) := (fun (q25 : Probe) (q26 : NSA.Obj.El
                                                                         (Arr q25.obj q21.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El (fixed ℕ)) (q28 : Plot q27) => have q29 := (Plot.app (@legal_ieval_const q25.obj q21.obj q26 q25)
                                                                         (plot_id q25) :); have q30 := (Plot.app (@legal_ieval_const q21.obj q16.obj q22 q25) q29 :); have q31 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q25) q30 :);
                                                                         have q32 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q25) q31 :); have q33 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q25) q32 :); have q34 := (Plot.app
                                                                         (@legal_comp G kx C q25) (Plot.app (Plot.asLegal q5 q25) q33) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q25 :);
                                                                         have q38 := (fun (q36 : NSA.Obj.El q25.obj) => @instAddHy._proof_1 ℕ instAddNat (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q36))))) 1 :);
                                                                         have q39 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q35 (Plot.app (Plot.asLegal q10 q25) q32) :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                         (fixed ℕ)) 1 q25 :); have q41 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q39 q40) :);
                                                                         have q42 := (Transfer.Prog.plot_readType _ (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q35 q41) :); let q43 := (fun i => Span (q9 (ieval q13 (ieval q17
                                                                         (ieval q22 (ieval q26 i))))) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ (@Obj.legal_pi G kx C q25) q43 q42 :); have q46 := (fun (q45 : NSA.Obj.El q25.obj) => q14
                                                                         (ieval q17 (ieval q22 (ieval q26 q45))) :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ q44 q46 (@plot_proof q25 _ q46) :); have q58 := (fun (q48 : Probe) (q49 : NSA.Obj.El
                                                                         (Arr q48.obj q25.obj)) (q50 : (j : NSA.Obj.El q48.obj) → NSA.Obj.El (Span (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q49 j)))))))) (q51 : Plot q50) =>
                                                                         have q52 := (Plot.app (@legal_ieval_const q48.obj q25.obj q49 q48) (plot_id q48) :); have q53 := (Plot.app (@legal_ieval_const q25.obj q21.obj q26 q48) q52 :);
                                                                         have q54 := (Plot.app (@legal_ieval_const q21.obj q16.obj q22 q48) q53 :); have q55 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q48) q54 :);
                                                                         have q56 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q48) q55 :); have q57 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q48) q56 :); (Plot.app
                                                                         (Plot.asLegal q5 q48) q57 :) :); have q59 := (@plot_fun q25 (fun i => NSA.Obj.El (Span (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))))) (fun i x =>
                                                                         HX.Obj C) q11 q6 (fun i => instLawElInternalSpaceDyn (Span (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))))) (fun i x => instLawProdInternalSpaceDynZoneSpace)
                                                                         (fun i i_1 => q4 (ieval q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i)))))) q58 :); have q60 := (Plot.app (Plot.app q34 (Plot.app q47 q59)) (Plot.app
                                                                         (Plot.asLegal q5 q25) q33) :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_eval G kx C q25) q43 q42 :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ q61 q46
                                                                         (@plot_proof q25 _ q46) :); have q81 : (∀ (q63 : NSA.Obj.El q25.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.fst.snd + 1)) (fun ρ =>
                                                                                                       ⟨min ρ.snd ρ.fst.snd, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q63))))))
                                                                                                       (q27 q63)) (Span (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q63))))))) := (fun (q63 : NSA.Obj.El q25.obj) => let q69 := (q9
                                                                         (ieval q13 (ieval q17 (ieval q22 (ieval q26 q63)))) :); have q80 := (fun (q64 : ShelfModel.Stage) => have q78 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q64
                                                                         (q27 q63) q65) => have q76 := (fun (q67 : ShelfModel.Sample → ℕ) (q68 : Rep q64 q69 q67) => have q70 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                         (@instAddHy._proof_1 ℕ instAddNat q69 1) _ (@Transfer.Prog.models_push q64 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q64 (PUnit.{1}) _ _ _ q69 _ q67
                                                                         (@Transfer.Prog.models_empty q64) q68) (@Transfer.tr_std q64 ℕ _)) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q69 + 1) _ (fun i =>
                                                                         q67 i + 1) (@Transfer.Prog.models_empty q64) q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _
                                                                         (fun ρ => ℕ) (fixed ℕ) _ q69 _ q67 (@Transfer.Prog.models_empty q64) q68 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                         (q27 q63) _ q65 q73 q66 :); have q75 := (@Transfer.Prog.fits q64 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
                                                                         ⟨min ρ.2 ρ.1.2, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                         (fixed ℕ) Transfer.Prog.empty q69) (q27 q63)) (Span q69) (fun i => ⟨⟨PUnit.unit, q67 i⟩, q65 i⟩) q74 q72 :); (Transfer.doneBase q64 _ q75 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℕ) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℕ) q78 :) :);
                                                                         (Transfer.doneClose _ _ q80 :) :); have q82 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q81 (@Transfer.Prog.plot_push q25 _ _ _ _ q27 q39 q28) :);
                                                                         have q83 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q62 q59) (fun i => point (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))) (q27 i)) q82 :); have q84 := (Plot.app
                                                                         (@legal_inv G kx C q25) (Plot.app q47 q59) :); have q85 := (Plot.app (@legal_drive G kx C q25) (Plot.app (Plot.asLegal q5 q25) q33) :); have q86 := (Plot.app q85
                                                                         (Plot.app (Plot.asLegal q10 q25) q32) :); have q87 := (@Plot.app _ _ _ _ _ _ _ _ q86 q46 (@plot_proof q25 _ q46) :); have q88 := (Plot.app q87 (Plot.app
                                                                         (Plot.asLegal q19 q25) q30) :); have q91 := (fun (q89 : NSA.Obj.El q25.obj) => @bij _ _ _ _ _ (q14 (ieval q17 (ieval q22 (ieval q26 q89)))) _ (q23 (ieval q26 q89)) :);
                                                                         have q92 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q84 (Plot.app q47 q59)) q88) q91 (@plot_proof q25 _ q91) :); have q93 := (Plot.app
                                                                         (@Plot.app q25 _ _ q6 _ _ _ _ (Plot.app q34 (Plot.app q47 q59)) _ (Plot.app q47 q59)) q92 :); have q94 := (@Plot.app _ _ _ _ _ _ _ _
                                                                         (@legal_single G kx C q25) q43 q42 :); have q95 := (@Plot.app _ _ _ _ _ _ _ _ q94 q46 (@plot_proof q25 _ q46) :);
                                                                         have q114 : (∀ (q96 : NSA.Obj.El q25.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.fst.snd + 1)) (fun ρ =>
                                                                           ⟨min ρ.snd ρ.fst.snd, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                           (fixed ℕ) Transfer.Prog.empty (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q96)))))) 0) (Span (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q96))))))) := (fun
                                                                         (q96 : NSA.Obj.El q25.obj) => let q102 := (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q96)))) :); have q113 := (fun (q97 : ShelfModel.Stage) => have q111 := (fun
                                                                         (q98 : ShelfModel.Sample → ℕ) (q99 : @Rep q97 (fixed ℕ) (fun i => ℕ) 0 q98) => have q109 := (fun (q100 : ShelfModel.Sample → ℕ) (q101 : Rep q97 q102 q100) =>
                                                                         have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q102 1) _ (@Transfer.Prog.models_push q97 _ _ _ _ _ _ _
                                                                         (@Transfer.Prog.models_push q97 (PUnit.{1}) _ _ _ q102 _ q100 (@Transfer.Prog.models_empty q97) q101) (@Transfer.tr_std q97 ℕ _)) :);
                                                                         have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q102 + 1) _ (fun i => q100 i + 1) (@Transfer.Prog.models_empty q97) q103 :);
                                                                         have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q102 _ q100
                                                                         (@Transfer.Prog.models_empty q97) q101 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ q98 q106 q99 :);
                                                                         have q108 := (@Transfer.Prog.fits q97 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, point._proof_1 ρ⟩) (Transfer.Prog.push
                                                                         ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q102) 0) (Span q102) (fun i =>
                                                                         ⟨⟨PUnit.unit, q100 i⟩, q98 i⟩) q107 q105 :); (Transfer.doneBase q97 _ q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 Type ℕ) q109 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 Type ℕ) q111 :) :); (Transfer.doneClose _ _ q113 :) :); have q115 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                         (fixed ℕ)) 0 q25 :); have q116 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q114 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q39 q115) :);
                                                                         have q117 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q95 q59) (fun i => point (q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))) 0) q116 :); (Plot.app
                                                                         (Plot.app q60 q83) (Plot.app q93 q117) :) :); (@plot_fun q21 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => Hom (q4 (ieval q8 (ieval q13 (ieval q17 (ieval q22 i))))) (q4
                                                                         (ieval q8 (ieval q13 (ieval q17 (ieval q22 i)))))) q11 C.zoneSpace (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawZoneSpace) (fun i k => comp (eval
                                                                         (fun x => q4 (ieval q8 (ieval q13 (ieval q17 (ieval q22 i))))) (point (q9 (ieval q13 (ieval q17 (ieval q22 i)))) k)) (comp (inv (drive (q9 (ieval q13 (ieval q17
                                                                         (ieval q22 i)))) (q18 (ieval q22 i))) (q124 (q9 (ieval q13 (ieval q17 (ieval q22 i)))) (q18 (ieval q22 i)) (q23 i))) (single (fun x => q4 (ieval q8 (ieval q13
                                                                         (ieval q17 (ieval q22 i))))) (point (q9 (ieval q13 (ieval q17 (ieval q22 i)))) 0)))) q123 :) :); (@plot_fun q16 (fun i => Legal (q18 i)) (fun i x => NSA.Obj.El
                                                                         (fixed ℕ) → Hom (q4 (ieval q8 (ieval q13 (ieval q17 i)))) (q4 (ieval q8 (ieval q13 (ieval q17 i))))) (trivialSpace Unit) q20 (fun i => instLawTrivialSpaceUnit (Legal
                                                                         (q18 i))) (fun i x => instLawForallHom) (fun i hf k => comp (eval (fun x => q4 (ieval q8 (ieval q13 (ieval q17 i)))) (point (q9 (ieval q13 (ieval q17 i))) k)) (comp
                                                                         (inv (drive (q9 (ieval q13 (ieval q17 i))) (q18 i)) (q124 (q9 (ieval q13 (ieval q17 i))) (q18 i) hf)) (single (fun x => q4 (ieval q8 (ieval q13 (ieval q17 i)))) (point
                                                                         (q9 (ieval q13 (ieval q17 i))) 0)))) q126 :) :); (@plot_fun q12 (fun i => NSA.Obj.El (fixed ℕ) → Hom (q4 (ieval q8 (ieval q13 i))) (q4 (ieval q8 (ieval q13 i))))
                                                                         (fun i x => Legal x → NSA.Obj.El (fixed ℕ) → Hom (q4 (ieval q8 (ieval q13 i))) (q4 (ieval q8 (ieval q13 i)))) q20 q129 (fun i => instLawForallHom) (fun i x =>
                                                                         instLawForallHom) (fun i f hf k => comp (eval (fun x => q4 (ieval q8 (ieval q13 i))) (point (q9 (ieval q13 i)) k)) (comp (inv (drive (q9 (ieval q13 i)) f) (q124 (q9
                                                                         (ieval q13 i)) f hf)) (single (fun x => q4 (ieval q8 (ieval q13 i))) (point (q9 (ieval q13 i)) 0)))) q128 :) :); (@plot_fun q7 (fun i => Scale.Small G (Span (q9 i)))
                                                                         (fun i x => (f : NSA.Obj.El (fixed ℕ) → Hom (q4 (ieval q8 i)) (q4 (ieval q8 i))) → Legal f → NSA.Obj.El (fixed ℕ) → Hom (q4 (ieval q8 i)) (q4 (ieval q8 i)))
                                                                         (trivialSpace Unit) q132 (fun i => instLawTrivialSpaceUnit (Scale.Small G (Span (q9 i)))) (fun i x => instLawForallHom) (fun i [Scale.Small G (Span (q9 i))] f hf k =>
                                                                         comp (eval (fun x => q4 (ieval q8 i)) (point (q9 i) k)) (comp (inv (drive (q9 i) f) (q124 (q9 i) f hf)) (single (fun x => q4 (ieval q8 i)) (point
                                                                         (q9 i) 0)))) q131 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => [Scale.Small G (Span x)] → (f : NSA.Obj.El (fixed ℕ) → Hom (q4 i)
                                                                         (q4 i)) → Legal f → NSA.Obj.El (fixed ℕ) → Hom (q4 i) (q4 i)) q11 q135 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom)
                                                                         (fun i n [Scale.Small G (Span n)] f hf k => comp (eval (fun x => q4 i) (point n k)) (comp (inv (drive n f) (q124 n f hf)) (single (fun x => q4 i)
                                                                         (point n 0)))) q134 :) :); (@plot_fun q1 (fun i => HX.Obj C) (fun i x => (n : NSA.Obj.El (fixed ℕ)) → [Scale.Small G (Span n)] → (f : NSA.Obj.El
                                                                                                       (fixed ℕ) → Hom x x) → Legal f → NSA.Obj.El (fixed ℕ) → Hom x x) q6 (Space.hom q11 q135) (fun i => instLawProdInternalSpaceDynZoneSpace)
                                                                                                       (fun i x => instLawForallHom) (fun i {V} n [Scale.Small G (Span n)] f hf k => comp (eval (fun x => V) (point n k)) (comp (inv (drive n f)
                                                                                                       (q124 n f hf)) (single (fun x => V) (point n 0)))) q137 :))

theorem path_zero : path n f hf 0 = id V := by
  ext x
  rw [path,comp_apply,comp_apply,eval_apply, id_apply, ← eval_zero n f hf,
    apply_inv,eval_single_self (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J)]

theorem path_succ (k) (hk : k < n) :
    path n f hf (k+1) = (f k).comp (path n f hf k) := by
  ext x
  have ne : point n (k+1) ≠ point n 0 := by
    (suffices q0 : ∀ (k n : ℕ), k < n → ¬Eq (α := Fin (n + OfNat.ofNat (nat_lit 1))) (⟨min (k + OfNat.ofNat (nat_lit 1)) n, point._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
       ℕ) PUnit.unit n) (k + OfNat.ofNat (nat_lit 1)))⟩ : Fin (n + OfNat.ofNat (nat_lit 1))) (⟨min (OfNat.ofNat (nat_lit 0)) n, point._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
       ℕ) PUnit.unit n) (OfNat.ofNat (nat_lit 0)))⟩ : Fin (n + OfNat.ofNat (nat_lit 1))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q14 := k + 1
        have q28 := fun (q11 : ShelfModel.Stage) => have q26 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 q14 q12) => have q24 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q11 n q15) => have q17 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ n _ q15 (@Transfer.Prog.models_empty q11) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ q12 q17 q13 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std q11 ℕ 1) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (n + 1) _ (fun i => q15 i + 1) (@Transfer.Prog.models_empty q11) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q11 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin
          (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q14) (Span n) (fun i =>
          ⟨⟨PUnit.unit, q15 i⟩, q12 i⟩) q18 q22 :); (Transfer.doneBase q11 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q26 :)
        have q49 := fun (q35 : ShelfModel.Stage) => have q47 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : @Rep q35 (fixed ℕ) (fun i => ℕ) 0 q36) => have q45 := (fun (q38 : ShelfModel.Sample → ℕ) (q39 : Rep q35 n q38) =>
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q38 (@Transfer.Prog.models_empty q35) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ q36 q40 q37 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q38 i + 1) (@Transfer.Prog.models_empty q35) (@Transfer.Prog.rep_read q35 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _
          (@Transfer.Prog.models_push q35 _ _ _ _ _ _ _ q40 (@Transfer.tr_std q35 ℕ _))) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q42 :); have q44 := (@Transfer.Prog.fits q35 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
          (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, point._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) 0) (Span n)
          (fun i => ⟨⟨PUnit.unit, q38 i⟩, q36 i⟩) q41 q43 :); (Transfer.doneBase q35 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℕ) q45 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℕ) q47 :)
        have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q57 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
          have q56 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i))
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q30 (@Transfer.tr_std q9.stage ℕ 1) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q2 (q9.run i) + 1) q29 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q33 :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q29 (@Transfer.tr_std q9.stage ℕ 0) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q50 :);
          have q52 := (Transfer.tr_eq _ _ (point n q14) (point n 0) _ _ q34 q51 :); have q54 := (fun (q53 : ShelfModel.Sample) => q0 _ _ (q10 q53) :); have q55 := (Transfer.finish _ _ (Transfer.tr_not _ _ q52) q54 :);
          (Transfer.doneBase q9.stage _ q55 :) :); (Transfer.dischargeProof _ _ _ hk _ q8 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q57 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q59 :)
        exact Transfer.doneClose _ _ q61); rename_i qc0; clear n qc0 path_succ k hk; intro k n hk); intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp only [path,comp_apply,eval_apply]
  rw [← sub_eq_zero, ← eval_succ n f hf _ k hk, apply_inv, eval_single_of_ne (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) ne]

end Advance

open Advance

theorem Advance.small {n : ℕˢ} (hn : G.Mod (n : ℝˢ)) :
    G.Small (Span n) := by
  apply Scale.small_hFin
  have e : ((n+1 : ℕˢ):ℝˢ) = n+1 := by (suffices q0 : ∀ {n : Nat}, @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))
                                          (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q9 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast n) 1
                                           have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                             have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q2 i + 1)
                                             (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (n + 1)) _ q7 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q4 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i))
                                             (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q1 ℝ 1) :); have q13 := (Transfer.tr_eq _ _
                                             (hnatCast (n + 1)) _ _ _ q8 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => @q0 (q2 q14)) :);
                                             (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
                                           exact Transfer.doneClose _ _ q18); clear n hn; intro n); simp
  rw [e]; (set_option backward.isDefEq.respectTransparency false in
           let q2 : (Hy ℝ) := hnatCast n + 1
           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
           let q6 := Tropic.Step.one q5
           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
           let q10 := Tropic.Step.two q5
           have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 2 (hnatCast n) 7 rfl rfl
           have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 0 q6 7 rfl rfl
           have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 1 q2 7 rfl rfl
           have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
           have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
           have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
           have q27 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q2 _ q13 q1 q8 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 q6 _ q12 q16
             (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast n)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
             (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ false _
             (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
             (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 hn q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _
             (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
             have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q1 q8 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
           exact Classical.byContradiction q27)

/-- Products of endomorphisms through length n (saturating at n).
Input morphisms aren't internal, so we don't use ordinary recursion.
Build a legal family by reading a column of an inverse triangular map.
See `advance_zero` and `advance_succ` below. -/
def advance (n : ℕˢ) (hn : G.Mod n) (f : ℕˢ → (V ⟶ₕ V)) (hf : Legal f)
    (k : ℕˢ) : V ⟶ₕ V :=
  @path G kx C V n (small hn) f hf k

theorem legal_advance : Legal (@advance G kx C) := by unfold advance; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                        plot_fun fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_path J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
                                                        (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app
                                                        (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                        (plot_id J_5))))))) (plot_proof fun i => small (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                        (legal_ieval_const r_4 J_5) (plot_id J_5))))) (plot_proof fun i => x_4 (ieval r_4 i))) a_5

variable (n : ℕˢ) (hn : G.Mod n) (f : ℕˢ → (V ⟶ₕ V)) (hf : Legal f)

@[simp] theorem advance_zero : advance n hn f hf 0 = id V := by
  have := small hn
  exact path_zero ..

theorem advance_succ (k) (hk : k < n) :
    advance n hn f hf (k+1) = (f k).comp (advance n hn f hf k) := by
  have := small hn
  exact path_succ _ _ _ k hk

end OAI.NumberTheory.RankCircuits.HX.Hom
