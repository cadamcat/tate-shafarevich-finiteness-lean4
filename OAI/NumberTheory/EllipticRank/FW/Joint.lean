-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FW.Ride

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

theorem packed {I : NSA.Obj.{0}} [G.Small I] (H D : V.Sub)
    (f g : I → (V ⟶ₕ V)) (clip : V ⟶ₕ V)
    (h : ∀ i, (f i).image H ≤ D)
    (recover : ∀ i, (g i).comp (f i) = clip)
    (off : ∀ i j, i ≠ j → (g i).comp (f j) = 0)
    (hf : Legal f) :
    G.res (hcard I) * (clip.image H).dim ≤ D.dim := by
  have t := Sub.peel (hw := by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto V J))
                                                                                                    (Plot.app (hf J) a)) (legal_auto H J)) (hr := by exact fun I_1 => plot_fun fun J r x a => legal_auto (Sub.dim (Hom.image clip H)) J)
    (fun _ : I => 0) (fun i => (f i).image H)
    (fun _ => (clip.image H).dim) (fun i => by
      refine ⟨V,g i,?_,?_⟩
      · intro j ne _
        rw [Hom.image_le,Hom.ker,← Hom.preimage_comp,off i j ne,Sub.le_iff]
        simp
      · rw [← Hom.image_comp,recover])
  rw [Scale.sum_const] at t
  exact t.trans (Sub.dim_mono (Sub.join_le (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto V J)) (Plot.app (hf J) a)) (legal_auto H J)) h))

abbrev R : Color := std red
abbrev B : Color := std blue
abbrev M : Color := std mark
abbrev F : Color := std fog

@[simp] theorem red_blue : R ≠ B := by (suffices q0 : ¬red = blue from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q1 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first Hue red) (@Transfer.tr_std ShelfModel.Stage.first Hue blue)
                                           exact Transfer.finish _ _ (Transfer.tr_not _ _ q1) (fun (q2 : ShelfModel.Sample) => q0))); decide

namespace Cube


variable {p : (NSA.fixed Stage)} (a : Cube p V)

theorem pack_in (s : Scene p) (P : Pack a.toSkeleton s) (i) :
    (P.toss i 0).image (a.drop s B) ≤ a.drop s B := by
  have := P.legal_toss
  exact a.drop_in s s B _ _ (P.keeps i)
    (a.ride_natural (hf := by exact fun I => Plot.app (this I) (legal_auto i I)) s s B (P.toss i) (
                                      fun k h => (P.natural i k (by (suffices q0 : ∀ (k : ℕ) {p : Stage}, k < Stage.full p blue → k < Stage.full p blue from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → Stage) (q15 : Rep q13 p q14) => have q16 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Stage) (NSA.fixed Stage) _ p _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stage.full ρ.2 blue) _
                                                                          (NSA.fixed ℕ) _ q16 (@Transfer.tr_std q13 Type ℕ) :); (Transfer.doneBase q13 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Stage) q18 :)
                                                                        have q23 := Transfer.doneClose _ _ q20
                                                                        have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                          (NSA.fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q29 := (fun (q4 : ShelfModel.Sample → Stage) (q5 : Rep q1 p q4) =>
                                                                          have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p B) _ (@Transfer.Prog.models_push q1 _ _ _ _ B _ _ (@Transfer.Prog.models_push q1
                                                                          (PUnit.{1}) _ _ _ p _ q4 (@Transfer.Prog.models_empty q1) q5) (@Transfer.tr_std q1 _ _)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _
                                                                          (width p B) _ (fun i => Stage.full (q4 i) blue) q6 q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q8 :); have q28 := (fun (q10 : Reidx q1)
                                                                          (q11 : ∀ (i : ShelfModel.Sample), q2 (q10.run i) < Stage.full (q4 (q10.run i)) blue) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ k _
                                                                          (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                          (NSA.fixed Stage) _ p _ (fun i => q4 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q5 q10) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                          (Transfer.doneClose _ _ q20) _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                                                          ℕ) (fun ρ => Stage.full ρ.2 blue) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℕ) q23) _ (fun i => Stage.full
                                                                          (q4 (q10.run i)) blue) q12 q22 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q27 := (Transfer.finish _ _ q25 (fun
                                                                          (q26 : ShelfModel.Sample) => q0 _ (q11 q26)) :); (Transfer.doneBase q10.stage _ q27 :) :); (Transfer.dischargeProof _ _ _ h _ q9 q28 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
                                                                        exact Transfer.doneClose _ _ q33); clear p a pack_in s P i this k h; intro k p h); exact h)).symm))

theorem small_pack : G.Small (HFin (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n ^ 130) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℕ) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ => ρ.2.n ^ 130 : ((_ : PUnit.{1}) × Stage → ℕ)) :) _ (NSA.fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                          (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                        exact Transfer.doneClose _ _ q8)))) ∧
    a.N^129 ≤ G.res (hcard (HFin (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n ^ 130) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℕ) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ => ρ.2.n ^ 130 : ((_ : PUnit.{1}) × Stage → ℕ)) :) _ (NSA.fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                        (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                      exact Transfer.doneClose _ _ q8))))) := by
  have e : (((Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n ^ 130) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℕ) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ => ρ.2.n ^ 130 : ((_ : PUnit.{1}) × Stage → ℕ)) :) _ (NSA.fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                    (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                  exact Transfer.doneClose _ _ q8))):ℕˢ):ℝˢ) = (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℝ) (by
                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                      (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q4
                                                                      (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                                    exact Transfer.doneClose _ _ q8)))^130 := by 
                                                   (suffices q0 : ∀ {p : Stage}, Nat.cast (p.n ^ 130) = Stage.N p ^ 130 from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       let q4 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p
                                                       have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                         (NSA.fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ => ρ.2.n ^ 130 : ((_ : PUnit.{1}) × Stage → ℕ)) :) _
                                                         (NSA.fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :); (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q10 :)
                                                       have q13 := Transfer.doneClose _ _ q12
                                                       let q14 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => ρ.2.n ^ 130) q4 (NSA.fixed ℕ) q13
                                                       have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → Stage) (q22 : Rep q20 p q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                         (NSA.fixed Stage) _ p _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q23
                                                         (@Transfer.tr_std q20 Type ℝ) :); (Transfer.doneBase q20 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type Stage) q25 :)
                                                       have q28 := Transfer.doneClose _ _ q27
                                                       have q29 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 130 (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q4 (NSA.fixed ℝ) q28)
                                                       have q35 := fun (q1 : ShelfModel.Stage) => have q16 := (@Transfer.Prog.models_empty q1 :); have q33 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) =>
                                                         have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                         have q17 := (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ q14 _ (fun i => (q2 i).n ^ 130 :) q16 q17 :);
                                                         have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q14) _ q18 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ q29 _ (@Transfer.Prog.models_push q1
                                                         (PUnit.{1}) _ _ _ _ _ _ q16 (@Transfer.Prog.rep_read q1 _ _ _ q4 _ q28 _ q15)) :); have q32 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hnatCast q14) _ _ _ q19 q30) (fun
                                                         (q31 : ShelfModel.Sample) => @q0 (q2 q31)) :); (Transfer.doneBase q1 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q33 :)
                                                       exact Transfer.doneClose _ _ q35); clear p a small_pack; intro p); simp [Stage.N]
  have c : (hcard (HFin (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n ^ 130) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℕ) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ => ρ.2.n ^ 130 : ((_ : PUnit.{1}) × Stage → ℕ)) :) _ (NSA.fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                               (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                             exact Transfer.doneClose _ _ q8)))):ℝˢ) = (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℝ) (by
                                                                           (set_option backward.isDefEq.respectTransparency false in
                                                                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _
                                                                              (NSA.fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                                            exact Transfer.doneClose _ _ q8)))^130 := by 
                                                           (suffices q0 : ∀ {p : Stage}, Nat.cast (Nat.card (Fin (p.n ^ 130))) = Stage.N p ^ 130 from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               let q4 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p
                                                               have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                 (NSA.fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ => ρ.2.n ^ 130 : ((_ : PUnit.{1}) × Stage → ℕ)) :) _
                                                                 (NSA.fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :); (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q10 :)
                                                               have q13 := Transfer.doneClose _ _ q12
                                                               let q14 := HFin (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => ρ.2.n ^ 130) q4 (NSA.fixed ℕ) q13)
                                                               let q15 := hcard q14
                                                               have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                 (NSA.fixed Stage) _ p _ q26 (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q28
                                                                 (@Transfer.tr_std q25 Type ℝ) :); (Transfer.doneBase q25 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q30 :)
                                                               have q33 := Transfer.doneClose _ _ q32
                                                               have q34 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 130 (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q4 (NSA.fixed ℝ) q33)
                                                               have q40 := fun (q1 : ShelfModel.Stage) => have q17 := (@Transfer.Prog.models_empty q1 :); have q38 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) =>
                                                                 have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                 have q18 := (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage)
                                                                 (fun ρ => ℕ) (fun ρ => ρ.2.n ^ 130) q4 (NSA.fixed ℕ) q13 :) _ (fun i => (q2 i).n ^ 130 :) q17 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :);
                                                                 have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin ((q2 i).n ^ 130) :) (@Transfer.Prog.models_empty q1) q20 :);
                                                                 have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q14) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ q15 _ (fun i => Nat.card
                                                                 (Fin ((q2 i).n ^ 130)) :) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q15) _ q23 :);
                                                                 have q35 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ q17 (@Transfer.Prog.rep_read q1 _ _ _ q4 _ q33 _ q16)) :);
                                                                 have q37 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hnatCast q15) _ _ _ q24 q35) (fun (q36 : ShelfModel.Sample) => @q0 (q2 q36)) :); (Transfer.doneBase q1 _ q37 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q38 :)
                                                               exact Transfer.doneClose _ _ q40); clear p a small_pack e; intro p); simp [Stage.N]
  unfold N pop
  constructor
  · apply Scale.small_hFin
    rw [e]
    (set_option backward.isDefEq.respectTransparency false in
     have q9 := fun (q2 : ShelfModel.Stage) => have q7 := (fun (q3 : ShelfModel.Sample → Stage) (q4 : Rep q2 p q3) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q3
       (@Transfer.Prog.models_empty q2) q4 :); have q6 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q5 (@Transfer.tr_std q2 Type ℝ) :); (Transfer.doneBase q2 _ q6 :) :);
       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 Type Stage) q7 :)
     have q10 := Transfer.doneClose _ _ q9
     let q11 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℝ) q10
     let q12 := q11 ^ 130
     have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q15 : Tropic.Kit := { K := NSA.Obj.El (NSA.fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q14 }
     let q16 := Tropic.Step.one q15
     have q20 := Tropic.spot_intro q15 ({ base := 523, env := Tropic.fork q15 0 (fun h => q16) (Tropic.fork q15 1 (fun h => q12) fun h => q11) }) 0 q16 523 rfl rfl
     have q21 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q20)
     have q22 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q21) 129
     have q24 := Tropic.spot_intro q15 ({ base := 523, env := Tropic.fork q15 0 (fun h => q16) (Tropic.fork q15 1 (fun h => q12) fun h => q11) }) 1 q12 523 rfl rfl
     have q25 := Tropic.checked q15 ({ base := 523, env := Tropic.fork q15 0 (fun h => q16) (Tropic.fork q15 1 (fun h => q12) fun h => q11) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 523 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 0))) 129) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 523 2)) 130)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 2)))) 130)))) 523 rfl rfl
     have q27 := fun (q1 : ¬Scale.Mod G q12) => have q18 := (fun (q13 : Tropic.Good q15 false false q11) => Tropic.Step.cmp_z q15 (Scale.v G) q12 q16 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q15 q11 q12 129 rfl) q13) :);
       have q19 := (Tropic.Step.cmp_link q15 (Scale.v G) q11 q16 (@mod_n G kx C p V a) q18 :); have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofPow q15 _ q11 _
       (@Tropic.spot_intro q15 _ 2 q11 523 rfl rfl) q12 _ (@Tropic.spot_intro q15 _ 1 q12 523 rfl rfl) 130 rfl q18)) _ (@Tropic.Mag.times q15 _ _ _ (@Tropic.Mag.weak q15 _ _ _ q11 _ (@Tropic.spot_intro q15 _ 2 q11 523 rfl rfl) q16 _ q20
       (@mod_n G kx C p V a) q18 (@Tropic.Mag.rootMark q15 _)) 130) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q24 q1 q19 _ (Tropic.Mag.plus _ _ _ _ q22 _ q23) q25 :); (Tropic.Mag.finish _ _ q26 :)
     exact Classical.byContradiction q27)
  · rw [c]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p
     have q3 := pop._proof_1 p
     let q4 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q2 (NSA.fixed ℝ) q3
     let q5 := Scale.res G q4
     have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Stage) (q8 : Rep q6 p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q7
       (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q9 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :);
       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stage) q11 :)
     have q14 := Transfer.doneClose _ _ q13
     let q15 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q2 (NSA.fixed ℝ) q14
     let q16 := q15 ^ 130
     let q17 := Scale.res G q16
     have q19 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q20 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q19 }
     let q21 := Tropic.Step.one q20
     have q24 := fun (q22 : Tropic.Good q20 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q20 true true q15) (Tropic.Op.ltNot q20 (Tropic.Step.zero q20) q15) (stage_pos p) (Tropic.Step.of_zero q20 q15 true q22)
     have q25 := Tropic.Step.cmp_link q20 (Scale.v G) q15 q21 (@mod_n G kx C p V a) q24
     let q26 := Scale.R.val q17
     let q27 := q16 - q26
     let q28 := Scale.R.val q5
     let q29 := q28 ^ 129
     let q30 : (Tropic.Basis q20) := { base := 1041, env := Tropic.fork q20 3 (Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q27) fun h => q21) (Tropic.fork q20 2 (fun h => q15) fun h => q16)) (Tropic.fork q20 5 (Tropic.fork q20 4
       (fun h => Tropic.Op.sub q20 q29 q26) fun h => q26) (Tropic.fork q20 6 (fun h => q29) (Tropic.fork q20 7 (fun h => q28) fun h => q4 - q28))) }
     have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q20 q30 1 q21 1041 rfl rfl)
     have q32 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q31)
     have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q30 _ _ (@Tropic.Mag.weak q20 q30 _ _ q15 _ (@Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) q21 _ (Tropic.spot_intro q20 q30 1 q21 1041 rfl rfl) (@mod_n G kx C p V a) q24
       (@Tropic.Mag.rootMark q20 _)) 130) _ (@Tropic.Mag.ofUnit q20 q30 _ _ (@Tropic.Mag.ofPow q20 q30 q15 _ (@Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) q16 _ (@Tropic.spot_intro q20 q30 3 q16 1041 rfl rfl) 130 rfl q24))
     have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q32 129) _ q33
     have q36 := fun (q18 : ¬Tropic.Cmp q20 (Scale.v G) q16 q21) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 _ 1 q21 1041 rfl rfl) _ _ (@Tropic.spot_intro q20 _ 3 q16 1041 rfl rfl) q18 q25 _ q34
       (@Tropic.checked q20 q30 _ 1041 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :)
     have q37 := Tropic.Op.impApp _ _ (@Scale.res_approx G q16) (Classical.byContradiction q36)
     have q38 := @Iff.mp _ (¬Tropic.Cmp q20 (Scale.v G) q21 q27) (@Iff.refl _) q37
     have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q30 0 q27 1041 rfl rfl) _ _ (Tropic.spot_intro q20 q30 5 q26 1041 rfl rfl) _ _ (Tropic.spot_intro q20 q30 3 q16 1041 rfl rfl) (Tropic.Op.subRow q20 q16 q26)
     have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q30 _ (@Tropic.Lin.radd q20 q30 _ _ (@Tropic.spot_intro q20 q30 4 _ 1041 rfl rfl) q26 _ (@Tropic.spot_intro q20 q30 5 q26 1041 rfl rfl) q29 _
       (@Tropic.spot_intro q20 q30 6 q29 1041 rfl rfl) (@Tropic.Op.subRow q20 q29 q26))) _ q40
     have q44 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzNeg q20 q30 _ (@Tropic.Lin.radd q20 q30 _ _ (@Tropic.spot_intro q20 q30 8 _ 1041 rfl rfl) q28 _ (Tropic.spot_intro q20 q30 7 q28 1041 rfl rfl) q15 _
       (@Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) (@Tropic.Op.subRow q20 q15 q28)))
     let q46 := Tropic.Step.two q20
     have q51 := fun (q48 : Tropic.Good q20 false false q16) => have q49 := (Tropic.Step.of_zero q20 q15 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q20 q15 q16 129 rfl) q48) :);
       (@Iff.mp (0 < q15) (¬Tropic.Good q20 true true q15) (Tropic.Op.ltNot q20 (Tropic.Step.zero q20) q15) (stage_pos p) q49 :)
     have q59 := @Iff.mp _ (¬Tropic.Cmp q20 q46 q15 q21) (@Iff.refl _) (@big G kx C p V a)
     have q60 := Tropic.checked q20 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1041 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1041 1))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1041 7)) 129) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 1041 2)) 130) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1041 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 3)))) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1041 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 7)))) 129))))) 1041 rfl rfl
     have q78 := fun (q42 : Tropic.Promo q20 true q16 q29) => have q53 := (fun (q47 : Tropic.Good q20 false false q28) => Tropic.Step.cmp_link _ q46 _ _ (Tropic.Step.promo_cmp _ _ _ _ q42) q51 (@Iff.mpr _ _
       (@Tropic.Step.pow_zero_link q20 q28 q29 128 rfl) q47) :); have q54 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q20 q30 7 q28 1041 rfl rfl) _ _ (Tropic.spot_intro q20 q30 6 q29 1041 rfl rfl) _ rfl q53 :);
       have q55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q31) _ (Tropic.Mag.ofUnit _ _ q46 _ q54) :); have q56 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q20 q30 3 q16 1041 rfl rfl) _ _
       (Tropic.spot_intro q20 q30 6 q29 1041 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q42) q51 (Tropic.Mag.rootMark q20 q46) :); have q62 := (fun (q45 : Tropic.Cmp q20 q46 q28 q15) => have q57 := (Tropic.Mag.plus _ _ _ _ q56 _
       (@Tropic.Mag.times q20 q30 q46 _ (@Tropic.Mag.weak q20 q30 q46 q46 q28 _ (Tropic.spot_intro q20 q30 7 q28 1041 rfl rfl) q15 _ (Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) q45 q53 (Tropic.Mag.rootMark q20 q46)) 129) :);
       have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q30 q46 _ (@Tropic.Mag.negUnit q20 q30 _ (@Tropic.Mag.ofPow q20 q30 q15 _ (Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) q16 _
       (Tropic.spot_intro q20 q30 3 q16 1041 rfl rfl) 130 rfl q24))) _ q57 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q30 1 q21 1041 rfl rfl) _ _ (Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) q59 q25 _
       (Tropic.Mag.plus _ _ _ _ q55 _ q58) q60 :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) q62 :); have q67 := (fun
       (q65 : Tropic.Good q20 true true q28) => Tropic.Step.promo_sign _ _ _ _ q42 (@Iff.mpr _ _ (@Tropic.Step.pow_odd q20 q28 q29 64 rfl _) q65) :); have q69 := (fun (q43 : ¬Tropic.Promo q20 false q28 (q4 - q28)) =>
       have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 2))) q63 (Tropic.Pack.spot (Nat.pow 1041 8)) (@Tropic.Lin.ofNotPromo q20 q30 q28 _ _ _ (@Tropic.spot_intro q20 q30 8 _ 1041 rfl rfl) q43) :);
       (Tropic.Lin.finish q20 q30 true q28 true (Tropic.Pack.spot (Nat.pow 1041 7)) (Tropic.spot_intro q20 q30 7 q28 1041 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1041 8))
       (Tropic.Pack.spot (Nat.pow 1041 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 2))) (Tropic.Pack.spot (Nat.pow 1041 8))))
       (Tropic.Lin.plus _ _ _ _ _ q44 _ q64) 0 (@Tropic.checked q20 q30 _ 1041 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _
       (Scale.v G) _ q31) _ (@Tropic.Mag.plus q20 q30 _ _ (@Tropic.Mag.ofUnit q20 q30 _ _ q54) _ (@Tropic.Mag.times q20 q30 _ _ (@Tropic.Mag.strong q20 q30 _ q46 q21 _ (Tropic.spot_intro q20 q30 1 q21 1041 rfl rfl) q15 _
       (Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) q59 q25) 130)) :); have q72 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q20 q30 8 _ 1041 rfl rfl) _ _ (Tropic.spot_intro q20 q30 1 q21 1041 rfl rfl) (@Iff.mp _ _
       (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@mod_n G kx C p V a))) (Tropic.Step.cmp_link _ q46 _ _ q70 q53) :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q72 128) _
       (@Tropic.Mag.ofUnit q20 q30 _ _ (@Tropic.Mag.negUnit q20 q30 _ (@Tropic.Mag.ofPow q20 q30 q15 _ (Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) q16 _ (Tropic.spot_intro q20 q30 3 q16 1041 rfl rfl) 130 rfl q24))) :);
       have q74 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q20 q30 3 q16 1041 rfl rfl) _ _ (Tropic.spot_intro q20 q30 6 q29 1041 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q42) q51 (Tropic.Mag.twoMark q20 (Scale.v G)) :);
       have q75 := (Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.times q20 q30 _ _ (@Tropic.Mag.weak q20 q30 _ q46 q28 _ (Tropic.spot_intro q20 q30 7 q28 1041 rfl rfl) _ _ (@Tropic.spot_intro q20 q30 8 _ 1041 rfl rfl) q70 q53
       (Tropic.Mag.twoMark q20 (Scale.v G))) 129) :); have q76 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q73 _ q75) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q30 8 _ 1041 rfl rfl) _ _
       (Tropic.spot_intro q20 q30 1 q21 1041 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@mod_n G kx C p V a))) (Tropic.Step.cmp_link _ q46 _ _ q70 q53) _ q76
       (@Tropic.checked q20 q30 _ 1041 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :)
     have q79 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q30 6 q29 1041 rfl rfl) q78
     have q80 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 6))) q79
     have q90 := fun (q87 : Tropic.Good q20 true true q16) => have q88 := (Tropic.Step.of_zero q20 q15 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q20 q15 q16 129 rfl) (@Tropic.Step.sign_zero q20 q16
       (@Tropic.Step.pow_even q20 q15 q16 65 rfl) q87)) :); (@Iff.mp (0 < q15) (¬Tropic.Good q20 true true q15) (Tropic.Op.ltNot q20 (Tropic.Step.zero q20) q15) (stage_pos p) q88 :)
     have q96 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q31) 129
     have q97 := Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.times q20 q30 _ _ (@Tropic.Mag.strong q20 q30 _ q46 q21 _ (Tropic.spot_intro q20 q30 1 q21 1041 rfl rfl) q15 _ (Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) q59 q25) 130)
     have q98 := Tropic.checked q20 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1041 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 1041 1)) 129) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1041 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 1)))) 130)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 1041 2)) 130) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1041 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 3))))))) 1041 rfl rfl
     have q100 := fun (q1 : (¬q5 ^ 129 ≤ q17 :)) => have q83 := (fun (q81 : ¬Tropic.Good q20 true false (Tropic.Op.sub q20 q29 q26)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q17) (@Iff.mpr _ _ (@Tropic.Op.leSub q20 q29 q26)
       (@Tropic.Step.sign_cover q20 _ q81))) :); have q84 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q20 q30 4 _ 1041 rfl rfl) (Classical.byContradiction q83) :); have q92 := (fun (q39 : ¬Tropic.Promo q20 true q16 q27) =>
       have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q30 0 q27 1041 rfl rfl) q39 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1041 4)) q84 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 1041 0))) q85 :); (Tropic.Lin.finish q20 q30 true q16 true (Tropic.Pack.spot (Nat.pow 1041 3)) (Tropic.spot_intro q20 q30 3 q16 1041 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1041 4)) (Tropic.Pack.spot (Nat.pow 1041 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 1041 0)) (Tropic.Pack.spot (Nat.pow 1041 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1041 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1041 0))))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q86) 0 (@Tropic.checked q20 q30 _ 1041 rfl rfl) q90 :) :); have q93 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92) :);
       have q94 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q20 q30 3 q16 1041 rfl rfl) _ _ (Tropic.spot_intro q20 q30 0 q27 1041 rfl rfl) q93 q51 (Tropic.Mag.twoMark q20 (Scale.v G)) :); have q95 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q20 q30 _ _ (@Tropic.Mag.negUnit q20 q30 _ (@Tropic.Mag.ofPow q20 q30 q15 _ (Tropic.spot_intro q20 q30 2 q15 1041 rfl rfl) q16 _ (Tropic.spot_intro q20 q30 3 q16 1041 rfl rfl) 130 rfl q24))) _ q94 :);
       have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q30 0 q27 1041 rfl rfl) _ _ (Tropic.spot_intro q20 q30 1 q21 1041 rfl rfl) q38 (Tropic.Step.cmp_link _ q46 _ _ q93 q51) _ (Tropic.Mag.plus _ _ _ _ q97 _ q95) q98 :);
       (Tropic.Mag.finish _ _ q99 :)
     exact Classical.byContradiction q100)

/-- Bound one step of joint nullity via a Pack.
The tosses preserve the blue drop by naturality. So on that drop
clipped dimension is small by `packed`; clipping also has small
nullity on the red step kernel. -/
theorem joint_paid (s : Scene p) (P : Pack a.toSkeleton s) :
    (a.drop s B ⊓ (a.edge s R).ker).dim ≤ a.signal / a.N^120 := by
  let H := a.drop s B ⊓ (a.edge s R).ker
  have hpt := P.legal_toss
  have := a.small_pack.1
  have h : a.N^129 * (P.clip.image H).dim ≤ a.signal * a.N^3 :=
    (mul_le_mul_of_nonneg_right a.small_pack.2 (Sub.dim_nonneg _)).trans
      ((packed (hf := by exact fun I => plot_fun fun J r x a_1 => (Plot.app (Plot.app (hpt J) a_1 :) (legal_auto 0 J) :)) H _ (fun i => P.toss i 0) P.read P.clip (fun i =>
        ((P.toss i 0).image_mono (show H ≤ a.drop s B from inf_le_left)).trans (a.pack_in s P i))
        P.recover P.separates).trans (a.drop_bound s B))
  have k : (H ⊓ P.clip.ker).dim ≤ a.signal / a.N^200 := by
    refine le_trans (Sub.dim_mono ?_) P.miss
    exact inf_le_inf (inf_le_inf inf_le_left le_rfl) le_rfl

  change H.dim ≤ _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := a.signal
   let q3 := N a ^ 120
   let q4 := q2 / q3
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   have q9 := fun (q5 : Tropic.Good q7 false false (Tropic.Step.one q7)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
   let q10 := Tropic.Step.two q7
   let q11 := Tropic.Op.inv q7 q3
   let q12 := N a ^ 129
   let q13 := Sub.dim (Hom.image P.clip H)
   let q14 := q12 * q13
   let q15 := q2 * N a ^ 3
   let q16 := N a ^ 200
   let q17 := q2 / q16
   let q18 : (Tropic.Basis q7) := { base := 575, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => N a) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q11)
                                      fun h => q2))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q4) fun h => q12) (Tropic.fork q7 7 (fun h => q13) (Tropic.fork q7 8 (fun h => q14) fun h => N a ^ 3)))) (Tropic.fork q7 14
     (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q15) fun h => Tropic.Op.sub q7 (Sub.dim H) q4) (Tropic.fork q7 12 (fun h => Sub.dim H) (Tropic.fork q7 13 (fun h => Sub.dim (H ⊓ Hom.ker P.clip)) fun h => Sub.dim
     (H ⊓ Hom.ker P.clip) + q13))) (Tropic.fork q7 17 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Sub.dim (H ⊓ Hom.ker P.clip) + q13) (Sub.dim H)) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 (Sub.dim (H ⊓ Hom.ker P.clip)) q17) fun h =>
     q17)) (Tropic.fork q7 18 (fun h => q16) (Tropic.fork q7 19 (fun h => Tropic.Op.inv q7 q16) fun h => Tropic.Op.sub q7 q14 q15)))) }
   have q19 := Tropic.spot_intro q7 q18 0 (Tropic.Step.one q7) 575 rfl rfl
   have q20 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.ofOne _ _ _ q19)
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q22 := @Iff.mp _ (¬Tropic.Cmp q7 q10 (N a) (Tropic.Step.one q7)) (Iff.refl (¬Growth.Grow 2 (N a) 1)) (And.left (@size G kx C V p a))
   have q23 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q18 1 (N a) 575 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q3 575 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q22)
   have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q20 6) _ (Tropic.Mag.ofUnit _ _ q10 _ q23)
   have q27 := fun (q25 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q3 119 rfl) q25)
   have q28 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q18 2 q3 575 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q11 575 rfl rfl) rfl q27
   let q30 := Tropic.Step.zero q7
   have q32 := fun (q29 : Tropic.Good q7 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q30 q2) (@signal_pos G kx C p V a) (Tropic.Step.of_zero q7 q2 true q29)
   have q35 := fun (q33 : Tropic.Good q7 false false q11) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q3 119 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q3 q11 rfl _ _) q33))
   have q36 := Tropic.Step.prod_nz q7 q2 q11 q4 (Tropic.Op.divRow q7 q2 q3) q32 q35
   have q37 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q18 4 q2 575 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q11 575 rfl rfl) _ _ (Tropic.spot_intro q7 q18 5 q4 575 rfl rfl) (Tropic.Op.divRow q7 q2 q3) q36
   have q38 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q37)
   have q39 := Tropic.Mag.ofUnit _ _ q10 _ (@Tropic.Mag.negUnit q7 q18 _ (@Tropic.Mag.ofPow q7 q18 _ _ (Tropic.spot_intro q7 q18 1 (N a) 575 rfl rfl) q12 _ (@Tropic.spot_intro q7 q18 6 q12 575 rfl rfl) 129 rfl
     (Tropic.Step.cmp_z _ _ _ _ q22)))
   have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q28) _ (Tropic.Mag.plus _ _ _ _ q38 _ q39)
   have q43 := fun (q41 : Tropic.Good q7 false false q12) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q12 128 rfl) q41)
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 11 _ 575 rfl rfl) q4 _ (Tropic.spot_intro q7 q18 5 q4 575 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 12 _ 575 rfl rfl)
     (@Tropic.Op.subRow q7 _ q4))) _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 13 _ 575 rfl rfl) q13 _ (Tropic.spot_intro q7 q18 7 q13 575 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 14 _ 575 rfl rfl) rfl)
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 15 _ 575 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 12 _ 575 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 14 _ 575 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 16 _ 575 rfl rfl) q17 _ (@Tropic.spot_intro q7 q18 17 q17 575 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 13 _ 575 rfl rfl)
     (@Tropic.Op.subRow q7 _ q17))
   have q47 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46)
   have q54 := Tropic.spot_intro q7 q18 15 (Tropic.Op.sub q7 (Sub.dim (H ⊓ Hom.ker P.clip) + q13) (Sub.dim H)) 575 rfl rfl
   have q55 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Sub.dim (H ⊓ Hom.ker P.clip) + q13) (Sub.dim H))) (@Tropic.Op.eqSub q7 _ _) (@Hom.dim_inf_ker_add_image G kx C V V P.clip H)
   have q56 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q54 (Tropic.Step.of_zero _ _ false q55)
   have q58 := Tropic.Mag.ofUnit _ _ q10 _ (@Tropic.Mag.negUnit q7 q18 _ (@Tropic.Mag.ofPow q7 q18 _ _ (Tropic.spot_intro q7 q18 1 (N a) 575 rfl rfl) q16 _ (@Tropic.spot_intro q7 q18 18 q16 575 rfl rfl) 200 rfl
     (Tropic.Step.cmp_z _ _ _ _ q22)))
   have q61 := fun (q59 : Tropic.Good q7 false false q16) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q16 199 rfl) q59)
   have q62 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q18 18 q16 575 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 19 _ 575 rfl rfl) rfl q61
   have q63 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q62)
   have q66 := fun (q64 : Tropic.Good q7 false false (Tropic.Op.inv q7 q16)) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q16 199 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q16 _ rfl _ _) q64))
   have q67 := Tropic.Step.prod_nz q7 q2 (Tropic.Op.inv q7 q16) q17 (Tropic.Op.divRow q7 q2 q16) q32 q66
   have q68 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q18 4 q2 575 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 19 _ 575 rfl rfl) _ _ (Tropic.spot_intro q7 q18 17 q17 575 rfl rfl) (Tropic.Op.divRow q7 q2 q16) q67
   have q73 := fun (q57 : Tropic.Cmp q7 q10 q4 q17) => have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q68) _ (@Tropic.Mag.plus q7 q18 q10 _ (@Tropic.Mag.times q7 q18 q10 _ (@Tropic.Mag.strong q7 q18 q10 q10 _ _ q19 _ _
     (Tropic.spot_intro q7 q18 1 (N a) 575 rfl rfl) q22 q9) 79) _ (@Tropic.Mag.weak q7 q18 q10 q10 q4 _ (Tropic.spot_intro q7 q18 5 q4 575 rfl rfl) q17 _ (Tropic.spot_intro q7 q18 17 q17 575 rfl rfl) q57 q36
     (@Tropic.Mag.rootMark q7 q10))) :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q63) _ q69 :); have q71 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q18 q10 _ (@Tropic.Mag.plus q7 q18 q10 _
     (@Tropic.Mag.times q7 q18 q10 _ q20 80) _ (Tropic.Mag.ofUnit _ _ q10 _ q23)) _ (@Tropic.Mag.plus q7 q18 q10 _ (Tropic.Mag.ofUnit _ _ q10 _ q28) _ q38)) _ q70 :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _
     (Tropic.spot_intro q7 q18 1 (N a) 575 rfl rfl) q22 q9 _ q71 (@Tropic.checked q7 q18 _ 575 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :)
   have q74 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 17 q17 575 rfl rfl) q73
   have q75 := Tropic.spot_intro q7 q18 16 (Tropic.Op.sub q7 (Sub.dim (H ⊓ Hom.ker P.clip)) q17) 575 rfl rfl
   have q76 := Tropic.Op.leSub q7 (Sub.dim (H ⊓ Hom.ker P.clip)) q17
   have q77 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Sub.dim (H ⊓ Hom.ker P.clip)) q17)) q76 k
   have q78 := Tropic.Lin.ofGood q7 q18 true q4 true (Tropic.Op.sub q7 (Sub.dim (H ⊓ Hom.ker P.clip)) q17) (Tropic.Pack.spot (Nat.pow 575 16)) q75 q77
   have q79 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 17))) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 16))) q78
   have q80 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 575 15)) q56 _ q79
   have q85 := fun (q83 : ¬Tropic.Good q7 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q30 q2) (@signal_pos G kx C p V a) (Tropic.Step.sign_cover _ _ q83)
   have q86 := Tropic.Step.prod_sign q7 q2 q11 q4 (Tropic.Op.divRow q7 q2 q3) false false (Classical.byContradiction q85) (@Iff.mpr _ _ (@Tropic.Step.inv_good q7 q3 q11 rfl _ _) (@Tropic.Step.pow_even q7 _ q3 60 rfl))
   have q88 := fun (q82 : Tropic.Good q7 true true q4) => Tropic.Step.prod_nz q7 q2 q11 q4 (Tropic.Op.divRow q7 q2 q3) q32 q35 (Tropic.Step.sign_zero _ _ q86 q82)
   have q94 := Tropic.spot_intro q7 q18 9 (N a ^ 3 :) 575 rfl rfl
   have q97 := fun (q95 : (Tropic.Good q7 false false (N a ^ 3) :)) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ _ 2 rfl) q95)
   have q98 := Tropic.Step.prod_nz q7 q2 (N a ^ 3 :) q15 rfl q32 q97
   have q99 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q18 4 q2 575 rfl rfl) _ _ q94 _ _ (Tropic.spot_intro q7 q18 10 q15 575 rfl rfl) rfl q98
   have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 q10 _ (@Tropic.Mag.ofPow q7 q18 _ _ (Tropic.spot_intro q7 q18 1 (N a) 575 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 9 _ 575 rfl rfl) 3 rfl (Tropic.Step.cmp_z _ _ _ _ q22))) _
     (Tropic.Mag.ofUnit _ _ q10 _ q99)
   have q104 := Tropic.spot_intro q7 q18 20 (Tropic.Op.sub q7 q14 q15) 575 rfl rfl
   have q105 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q14 q15)) (Tropic.Op.leSub q7 q14 q15) h
   have q106 := Tropic.Lin.ofGood q7 q18 true q14 true (Tropic.Op.sub q7 q14 q15) (Tropic.Pack.spot (Nat.pow 575 20)) q104 q105
   have q112 := fun (q110 : ¬Tropic.Good q7 true false q12) => @Iff.mp (0 < N a) (¬Tropic.Good q7 true true (N a)) (Tropic.Op.ltNot q7 q30 (N a)) (And.right (@size G kx C V p a)) (@Iff.mp _ _ (@Tropic.Step.pow_odd q7 _ q12 64 rfl _)
     (@Tropic.Step.sign_cover q7 q12 q110))
   have q113 := Tropic.Step.prod_sign q7 q12 q13 q14 rfl false false (Classical.byContradiction q112) (@Sub.dim_nonneg G kx C V (Hom.image P.clip H))
   have q122 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 575 0)) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 575 1)) 120) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 575 2)) (Tropic.Pack.spot (Nat.pow 575 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 4)) (Tropic.Pack.spot (Nat.pow 575 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 575 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 575 1)) 129) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 6)) (Tropic.Pack.spot (Nat.pow 575 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 575 1)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 4)) (Tropic.Pack.spot (Nat.pow 575 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 575 10)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 0)))) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 575 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 8))))))))) 575 rfl rfl
   have q124 := fun (q1 : ¬Sub.dim H ≤ q4) => have q50 := (fun (q48 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (Sub.dim H) q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q4) (@Tropic.Step.sign_cover q7 _ q48)) :);
     have q51 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q7 q18 11 _ 575 rfl rfl) (Classical.byContradiction q50) :); have q90 := (fun (q44 : ¬Tropic.Cmp q7 q10 q4 q13) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q18 7 q13 575 rfl rfl) q44 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 575 11)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 7))) q52 :); have q81 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q47 _ q53) _ q80 :); (Tropic.Lin.finish q7 q18 true q4 true (Tropic.Pack.spot (Nat.pow 575 5)) (Tropic.spot_intro q7 q18 5 q4 575 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 11)) (Tropic.Pack.spot (Nat.pow 575 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 12))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 13)) (Tropic.Pack.spot (Nat.pow 575 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 575 15)) (Tropic.Pack.spot (Nat.pow 575 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 16)) (Tropic.Pack.spot
     (Nat.pow 575 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 13)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 7))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 575 15)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 16)))))) q81 0 (@Tropic.checked q7 q18 _ 575 rfl rfl) q88 :) :);
     have q91 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q90) q36 :); have q92 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q18 6 q12 575 rfl rfl) _ _ (Tropic.spot_intro q7 q18 7 q13 575 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 8 q14 575 rfl rfl) rfl (Tropic.Step.prod_nz q7 q12 q13 q14 rfl q43 q91) :); have q93 := (Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q92) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q18 5 q4 575 rfl rfl) _ _ (Tropic.spot_intro q7 q18 7 q13 575 rfl rfl) (Classical.byContradiction q90) q36 (Tropic.Mag.rootMark q7 q10) :); have q115 := (fun (q109 : Tropic.Good q7 true true q14) =>
     Tropic.Step.prod_nz q7 q12 q13 q14 rfl q43 q91 (Tropic.Step.sign_zero _ _ q113 q109) :); have q117 := (fun (q102 : ¬Tropic.Cmp q7 q10 q14 q15) => have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q18 10 q15 575 rfl rfl) q102 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 10))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 20))) q106 :);
     have q108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q14 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 20 _ 575 rfl rfl) q15 _ (Tropic.spot_intro q7 q18 10 q15 575 rfl rfl) q14 _
     (Tropic.spot_intro q7 q18 8 q14 575 rfl rfl) (@Tropic.Op.subRow q7 q14 q15))) _ q107 :); (Tropic.Lin.finish q7 q18 true q14 true (Tropic.Pack.spot (Nat.pow 575 8)) (Tropic.spot_intro q7 q18 8 q14 575 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 575 20)) (Tropic.Pack.spot (Nat.pow 575 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 575 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 575 20))))) q108 0 (@Tropic.checked q7 q18 _ 575 rfl rfl) q115 :) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 8 q14 575 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 10 q15 575 rfl rfl) (Classical.byContradiction q117) (Tropic.Step.prod_nz q7 q12 q13 q14 rfl q43 q91) (Tropic.Mag.rootMark q7 q10) :); have q119 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q18 q10 _
     (@Tropic.Mag.strong q7 q18 q10 q10 _ _ q19 _ _ (Tropic.spot_intro q7 q18 1 (N a) 575 rfl rfl) q22 q9) 5) _ (Tropic.Mag.plus _ _ _ _ q101 _ q118) :); have q120 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q93 _ q100) _ q119 :);
     have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q24 _ q40) _ q120 :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q7 q18 1 (N a) 575 rfl rfl) q22 q9 _ q121 q122 :);
     (Tropic.Mag.finish _ _ q123 :)
   exact Classical.byContradiction q124)

/-- Joint nullity of the red and blue completions. -/
theorem joint (s : Scene p)
    (state : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => (delta% ρ.2).n red = 0 ∧ (delta% ρ.2).n blue = 0 ∧ (delta% ρ.2).n fog = Stage.spec (delta% (delta% ρ.1).2)) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p))
      (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s))) :
    (a.drop s B ⊓ (a.ride s R).ker).dim ≤ a.δ := by
  have h := Hom.advance_null (hU := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (legal_drop a J) (Transfer.Prog.plot_read ((_ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) × ℕ) (fun ρ => Board ρ.1.1.1.2)
                                         (fun ρ => Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push
                                         ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                         Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                         (NSA.fixed Stage) Transfer.Prog.empty p) s) R) J) a_1))) (legal_auto B J)) _ (a.mod_width R) (fun k => a.edge (s.push R k) R)
    (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (a.legal_edge J) (Transfer.Prog.plot_read ((_ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) × ℕ) (fun ρ => Board ρ.1.1.1.2) (fun ρ =>
          Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color
          (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s) R) J) a_1))) (legal_auto R J))
    (fun k => a.drop (s.push R k) B) (fun k _ => by
      simpa only [Scene.push_add] using a.edge_drop (s.push R k) R B red_blue)
    (a.signal / a.N^120)
    (fun k lt => by
      obtain ⟨P⟩ := a.pack (s.push R k)
        (by (suffices q0 : ∀ {p : Stage} (s : Board p), s.n red = 0 ∧ s.n blue = 0 ∧ s.n fog = Stage.spec p → ∀ k < Stage.full p red, (Board.push s red k).n red < Stage.full p red from (by
                set_option backward.isDefEq.respectTransparency false in
                have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q35 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i)))
                  (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                  have q8 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                  (NSA.fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n red = 0 ∧ ρ.2.n blue = 0 ∧ ρ.2.n fog = Stage.spec ρ.1.2) _ _ q8 :); have q34 := (fun
                  (q10 : Reidx q4.stage) (q11 : ∀ (i : ShelfModel.Sample), (q5 (q10.run i)).n red = 0 ∧ (q5 (q10.run i)).n blue = 0 ∧ (q5 (q10.run i)).n fog = Stage.spec (q2 (q4.run (q10.run i)))) =>
                  have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p R) _ (@Transfer.Prog.models_push _ _ _ _ _ R _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q10.stage)
                  (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q10)) (@Transfer.tr_std _ _ _)) :); have q32 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q10.stage k q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                  (NSA.fixed ℕ) _ k _ q12 (@Transfer.Prog.models_empty q10.stage) q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (width p R) _ (fun i => Stage.full (q2 (q4.run (q10.run i))) red) q14 q15 :);
                  have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q31 := (fun (q18 : Reidx q10.stage) (q19 : ∀ (i : ShelfModel.Sample), q12 (q18.run i) < Stage.full (q2 (q4.run (q10.run
                  (q18.run i)))) red) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
                  (Rep.reidx q3 q4) q10) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                  (NSA.fixed Stage) Transfer.Prog.empty p)) _ s _ (fun i => q5 (q10.run (q18.run i))) q20 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q5 q6 q10) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ R _
                  (fun i => red) q21 (@Transfer.tr_std q18.stage Hue red) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ k _ (fun i => q12 (q18.run i)) q22 (Rep.reidx q13 q18) :);
                  have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s R k) _ q23 :); have q25 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType
                  ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                  (NSA.fixed Stage) Transfer.Prog.empty p) (Scene.push s R k) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q18.run i)))⟩) (fun i => Board.push (q5 (q10.run (q18.run i))) red (q12 (q18.run i))) q20 q24 :);
                  have q26 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ (std red) _ (fun i => red) q25 (@Transfer.tr_std q18.stage Hue red) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                  ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 _ (q11 (q18.run q28)) _ (q19 q28) :); have q30 := (Transfer.finish (Scene.Pending (Scene.push s R k)
                  (std red)) _ q27 q29 :); (Transfer.doneBase q18.stage _ q30 :) :); (Transfer.dischargeProof _ _ _ lt _ q17 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q32 :) :);
                  (Transfer.dischargeProof _ _ _ state _ q9 q34 :) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q37 := (Transfer.Prog.rep_readType _
                  (fun ρ => Board ρ.2) _ _ q36 :); (Transfer.discharge _ _ _ _ _ q37 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q38 :)
                exact Transfer.doneClose _ _ q40); clear p a joint s state k lt; intro p s state k lt); simp [state.1,lt])
        (by (suffices q0 : ∀ {p : Stage} (s : Board p), s.n red = 0 ∧ s.n blue = 0 ∧ s.n fog = Stage.spec p → ∀ (k : ℕ), (Board.push s red k).n blue = 0 from (by
                set_option backward.isDefEq.respectTransparency false in
                have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q27 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i)))
                  (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                  have q8 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                  (NSA.fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n red = 0 ∧ ρ.2.n blue = 0 ∧ ρ.2.n fog = Stage.spec ρ.1.2) _ _ q8 :); have q26 := (fun
                  (q10 : Reidx q4.stage) (q11 : ∀ (i : ShelfModel.Sample), (q5 (q10.run i)).n red = 0 ∧ (q5 (q10.run i)).n blue = 0 ∧ (q5 (q10.run i)).n fog = Stage.spec (q2 (q4.run (q10.run i)))) => have q14 := (Transfer.Prog.models_push _
                  (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2)
                  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) _ s _ (fun i => q5 (q10.run i)) q14
                  (@Rep.reidx _ _ _ s q5 q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ R _ (fun i => red) q15 (@Transfer.tr_std q10.stage Hue red) :); have q24 := (fun (q12 : ShelfModel.Sample → ℕ)
                  (q13 : Rep q10.stage k q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ k _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s R k) _ q17 :);
                  have q19 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                  (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (Scene.push s R k) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Board.push (q5
                  (q10.run i)) red (q12 i)) q14 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n blue = 0) _ _ q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 _ (q11 q21) (q12 q21) :); (Transfer.doneBase q10.stage _
                  (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q24 :) :); (Transfer.dischargeProof _ _ _ state _ q9 q26 :) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                  Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q28 :); (Transfer.discharge _ _ _ _ _ q29 q27 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q30 :)
                exact Transfer.doneClose _ _ q32); clear p a joint s state k lt; intro p s state k); simp [state.2.1])
        (by (suffices q0 : ∀ {p : Stage} (s : Board p), s.n red = 0 ∧ s.n blue = 0 ∧ s.n fog = Stage.spec p → ∀ (k : ℕ), (Board.push s red k).n fog = Stage.spec p from (by
                set_option backward.isDefEq.respectTransparency false in
                have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q27 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i)))
                  (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                  have q8 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                  (NSA.fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n red = 0 ∧ ρ.2.n blue = 0 ∧ ρ.2.n fog = Stage.spec ρ.1.2) _ _ q8 :); have q26 := (fun
                  (q10 : Reidx q4.stage) (q11 : ∀ (i : ShelfModel.Sample), (q5 (q10.run i)).n red = 0 ∧ (q5 (q10.run i)).n blue = 0 ∧ (q5 (q10.run i)).n fog = Stage.spec (q2 (q4.run (q10.run i)))) => have q14 := (Transfer.Prog.models_push _
                  (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2)
                  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) _ s _ (fun i => q5 (q10.run i)) q14
                  (@Rep.reidx _ _ _ s q5 q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ R _ (fun i => red) q15 (@Transfer.tr_std q10.stage Hue red) :); have q24 := (fun (q12 : ShelfModel.Sample → ℕ)
                  (q13 : Rep q10.stage k q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ k _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s R k) _ q17 :);
                  have q19 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                  (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (Scene.push s R k) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Board.push (q5
                  (q10.run i)) red (q12 i)) q14 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n fog = Stage.spec ρ.1.2) _ _ q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 _ (q11 q21) (q12 q21) :);
                  (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q24 :) :); (Transfer.dischargeProof _ _ _ state _ q9 q26 :) :);
                  have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q28 :);
                  (Transfer.discharge _ _ _ _ _ q29 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q30 :)
                exact Transfer.doneClose _ _ q32); clear p a joint s state k lt; intro p s state k); simp [state.2.2])
      exact a.joint_paid _ P)
  rw [s.push_zero] at h
  refine h.trans ?_
  have t : (width p R : ℝˢ) = (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℝ) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                   exact Transfer.doneClose _ _ q8)))^100 := by (suffices q0 : ∀ {p : Stage}, Nat.cast (Stage.full p red) = Stage.N p ^ 100 from (by
                                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                                    have q4 := @hnatCast._proof_1 ℝ Real.instNatCast (width p R)
                                                                                    have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → Stage) (q9 : Rep q7 p q8) => have q10 := (Transfer.Prog.models_push _
                                                                                      (fun ρ => Stage) (NSA.fixed Stage) _ p _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                                                                      Stage.N ρ.2) _ (NSA.fixed ℝ) _ q10 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q11 :) :);
                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Stage) q12 :)
                                                                                    have q15 := Transfer.doneClose _ _ q14
                                                                                    have q16 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 100 (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2)
                                                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℝ) q15)
                                                                                    have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) =>
                                                                                      have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p R) _ (@Transfer.Prog.models_push q1 _ _ _ _ R _ _ (@Transfer.Prog.models_push q1
                                                                                      (PUnit.{1}) _ _ _ p _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 _ _)) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                      (NSA.fixed ℕ) _ (width p R) _ (fun i => Stage.full (q2 i) red) (@Transfer.Prog.models_empty q1) q5 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ q16 _
                                                                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q15 _
                                                                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ p _ q2 (@Transfer.Prog.models_empty q1) q3))) :); have q18 := (Transfer.tr_eq _ _ (hnatCast
                                                                                      (width p R)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q6) q17 :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => @q0
                                                                                      (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
                                                                                    exact Transfer.doneClose _ _ q23); clear p a joint s state h; intro p); exact p.cast_w
  have u : G.res (width p R) ≤ a.N ^ 101 := by
    unfold N pop; rw [t]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p
     have q10 := fun (q3 : ShelfModel.Stage) => have q8 := (fun (q4 : ShelfModel.Sample → Stage) (q5 : Rep q3 p q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q4
       (@Transfer.Prog.models_empty q3) q5 :); have q7 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q6 (@Transfer.tr_std q3 Type ℝ) :); (Transfer.doneBase q3 _ q7 :) :);
       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q3 Type Stage) q8 :)
     have q11 := Transfer.doneClose _ _ q10
     let q12 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q2 (NSA.fixed ℝ) q11
     let q13 := q12 ^ 100
     let q14 := Scale.res G q13
     have q15 := pop._proof_1 p
     let q16 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q2 (NSA.fixed ℝ) q15
     let q17 := Scale.res G q16
     have q18 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q19 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q18 }
     let q20 := Scale.R.val q14
     let q21 := Scale.R.val q17
     let q22 := q21 ^ 101
     let q23 := q13 - q20
     let q24 := Tropic.Step.one q19
     let q25 := q16 - q21
     let q26 : (Tropic.Basis q19) := { base := 611, env := Tropic.fork q19 3 (Tropic.fork q19 1 (Tropic.fork q19 0 (fun h => Tropic.Op.sub q19 q20 q22) fun h => q22) (Tropic.fork q19 2 (fun h => q20) fun h => q23)) (Tropic.fork q19 5
       (Tropic.fork q19 4 (fun h => q13) fun h => q24) (Tropic.fork q19 6 (fun h => q12) (Tropic.fork q19 7 (fun h => q21) fun h => q25))) }
     have q27 := Tropic.spot_intro q19 q26 0 (Tropic.Op.sub q19 q20 q22) 611 rfl rfl
     have q28 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro q19 q26 1 q22 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 2 q20 611 rfl rfl) (Tropic.Op.subRow q19 q20 q22)
     have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q19 q26 3 q23 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 2 q20 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 4 q13 611 rfl rfl) (Tropic.Op.subRow q19 q13 q20)
     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ (Tropic.Lin.rzNeg _ _ _ q29)
     let q37 := Tropic.Step.two q19
     have q40 := fun (q38 : Tropic.Good q19 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q19 true true q12) (Tropic.Op.ltNot q19 (Tropic.Step.zero q19) q12) (stage_pos p) (Tropic.Step.of_zero q19 q12 true q38)
     have q41 := Tropic.Step.cmp_link q19 (Scale.v G) q12 q24 (@mod_n G kx C p V a) q40
     have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q19 q26 5 q24 611 rfl rfl)
     have q47 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q19 q26 5 q24 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@big G kx C p V a)) q41
     have q50 := fun (q45 : Tropic.Promo q19 true q12 q25) => have q46 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) q40 :); have q48 := (Tropic.Mag.weak _ _ _ q37 _ _
       (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 8 q25 611 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q45) q40 (Tropic.Mag.twoMark q19 (Scale.v G)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q19 q26 8 q25 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 5 q24 611 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q16) (@mod_n G kx C p V a))) q46 _
       (Tropic.Mag.plus _ _ _ _ q47 _ q48) (@Tropic.checked q19 q26 _ 611 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :)
     have q51 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q19 q26 8 q25 611 rfl rfl) q50
     have q55 := fun (q43 : ¬Tropic.Cmp q19 q37 q12 q21) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q19 q26 7 q21 611 rfl rfl) q43 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 611 7))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 8))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q19 q26 _ q12 _ (@Tropic.Lin.radd q19 q26 q25 _
       (@Tropic.spot_intro q19 q26 8 q25 611 rfl rfl) q21 _ (Tropic.spot_intro q19 q26 7 q21 611 rfl rfl) q12 _ (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) (@Tropic.Op.subRow q19 q12 q21))) _ q52 :);
       (Tropic.Lin.finish q19 q26 true q12 true (Tropic.Pack.spot (Nat.pow 611 6)) (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 611 8)) (Tropic.Pack.spot
          (Nat.pow 611 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 8))))) q53 0
          (@Tropic.checked q19 q26 _ 611 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q19 (Tropic.Step.zero q19) q12) (stage_pos p)) :)
     have q56 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q40
     have q57 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q19 q26 7 q21 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 1 q22 611 rfl rfl) _ rfl q56
     have q58 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q57)
     have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q42) _ q58
     have q62 := fun (q60 : Tropic.Good q19 false false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q40 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q19 q21 q22 100 rfl) q60)
     have q66 := @Iff.mp _ (¬Tropic.Cmp q19 q37 q12 q24) (@Iff.refl _) (@big G kx C p V a)
     have q67 := Tropic.checked q19 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 611 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 611 5))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 611 7)) 101) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 611 6)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 611 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 6)))) 101)
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 611 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 1)))))))) 611 rfl rfl
     have q69 := fun (q36 : Tropic.Cmp q19 q37 q22 q13) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q19 q26 1 q22 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 4 q13 611 rfl rfl) q36 q62 (Tropic.Mag.rootMark q19 q37) :);
       have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q19 q26 q37 _ (@Tropic.Mag.weak q19 q26 q37 q37 q12 _ (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) q21 _ (Tropic.spot_intro q19 q26 7 q21 611 rfl rfl)
       (Classical.byContradiction q55) q40 (@Tropic.Mag.rootMark q19 q37)) 101) _ q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q19 q26 q37 _ (@Tropic.Mag.ofPow q19 q26 q12 _
       (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) q13 _ (Tropic.spot_intro q19 q26 4 q13 611 rfl rfl) 100 rfl q40)) _ q64 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q26 5 q24 611 rfl rfl) _ _
       (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) q66 q41 _ (Tropic.Mag.plus _ _ _ _ q59 _ q65) q67 :); (Tropic.Mag.finish _ _ q68 :)
     have q70 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q19 q26 4 q13 611 rfl rfl) q69
     have q73 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q42)
     have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q19 q26 _ _ (@Tropic.Mag.weak q19 q26 _ _ q12 _ (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) q24 _ (Tropic.spot_intro q19 q26 5 q24 611 rfl rfl) (@mod_n G kx C p V a) q40
       (@Tropic.Mag.rootMark q19 _)) 100) _ (@Tropic.Mag.ofUnit q19 q26 _ _ (@Tropic.Mag.ofPow q19 q26 q12 _ (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) q13 _ (Tropic.spot_intro q19 q26 4 q13 611 rfl rfl) 100 rfl q40))
     have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q73 99) _ q74
     have q77 := fun (q72 : ¬Tropic.Cmp q19 (Scale.v G) q13 q24) => have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q26 5 q24 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 4 q13 611 rfl rfl) q72 q41 _ q75
       (@Tropic.checked q19 q26 _ 611 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :)
     have q78 := Tropic.Op.impApp _ _ (@Scale.res_approx G q13) (Classical.byContradiction q77)
     have q79 := @Iff.mp _ (¬Tropic.Cmp q19 (Scale.v G) q24 q23) (@Iff.refl _) q78
     have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q42) _ (@Tropic.Mag.plus q19 q26 q37 _ q58 _ (@Tropic.Mag.ofUnit q19 q26 q37 _ (@Tropic.Mag.ofPow q19 q26 q12 _ (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) q13 _
       (Tropic.spot_intro q19 q26 4 q13 611 rfl rfl) 100 rfl q40)))
     have q88 := fun (q86 : ¬Tropic.Good q19 true false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q19 true true q12) (Tropic.Op.ltNot q19 (Tropic.Step.zero q19) q12) (stage_pos p) (Tropic.Step.sign_cover _ _ q86)
     have q89 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) (Classical.byContradiction q88)
     have q93 := fun (q90 : Tropic.Promo q19 true q21 q25) => have q91 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q90) q56 :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q19 q26 8 q25 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 5 q24 611 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q16) (@mod_n G kx C p V a))) q91 _
       (@Tropic.Mag.plus q19 q26 _ _ q47 _ (@Tropic.Mag.plus q19 q26 _ _ (@Tropic.Mag.weak q19 q26 _ q37 q12 _ (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) q21 _ (Tropic.spot_intro q19 q26 7 q21 611 rfl rfl)
       (Classical.byContradiction q55) q40 (Tropic.Mag.twoMark q19 (Scale.v G))) _ (@Tropic.Mag.weak q19 q26 _ q37 q21 _ (Tropic.spot_intro q19 q26 7 q21 611 rfl rfl) q25 _ (Tropic.spot_intro q19 q26 8 q25 611 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q90) q56 (Tropic.Mag.twoMark q19 (Scale.v G))))) (@Tropic.checked q19 q26 _ 611 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :)
     have q94 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q19 q26 8 q25 611 rfl rfl) q93
     have q95 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 611 6)) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 8))) q94
     have q96 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q19 q26 _ q21 _ (@Tropic.Lin.radd q19 q26 q25 _ (Tropic.spot_intro q19 q26 8 q25 611 rfl rfl) q21 _ (Tropic.spot_intro q19 q26 7 q21 611 rfl rfl) q12 _
       (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) (@Tropic.Op.subRow q19 q12 q21))) _ q95
     have q98 := fun (q85 : ¬Tropic.Good q19 true false q21) => Tropic.Lin.finish q19 q26 true q21 false (Tropic.Pack.spot (Nat.pow 611 7)) (Tropic.spot_intro q19 q26 7 q21 611 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 611 8)) (Tropic.Pack.spot (Nat.pow 611 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 611 6)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 611 8))))) q96 0 (@Tropic.checked q19 q26 _ 611 rfl rfl) q85
     have q99 := Iff.mpr (Tropic.Step.pow_odd q19 q21 q22 50 rfl false) (Classical.byContradiction q98)
     have q102 := fun (q84 : Tropic.Good q19 true true q22) => have q100 := (@Iff.mp (Tropic.Good q19 false false q22) (Tropic.Good q19 false false q21) (Tropic.Step.pow_zero_link q19 q21 q22 100 rfl) (Tropic.Step.sign_zero _ _ q99 q84) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q40 q100 :)
     have q124 := fun (q1 : (¬q14 ≤ q17 ^ 101 :)) => have q33 := (fun (q31 : ¬Tropic.Good q19 true false (Tropic.Op.sub q19 q20 q22)) => q1 (@Iff.mpr _ _ (@RTrop.le G q14 _) (@Iff.mpr _ _ (@Tropic.Op.leSub q19 q20 q22)
       (@Tropic.Step.sign_cover q19 _ q31))) :); have q34 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q27 (Classical.byContradiction q33) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q30) (Tropic.Pack.spot
       (Nat.pow 611 0)) q34 :); have q104 := (fun (q83 : ¬Tropic.Promo q19 true q22 q20) => Tropic.Lin.finish q19 q26 true q22 true (Tropic.Pack.spot (Nat.pow 611 1)) (Tropic.spot_intro q19 q26 1 q22 611 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 611 0)) (Tropic.Pack.spot (Nat.pow 611 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 611 2))) (Tropic.Pack.spot (Nat.pow 611 0)))) (@Tropic.Lin.plus q19 q26 _ q22 _ (@Tropic.Lin.ofZero q19 q26 _ q22 _ (Tropic.Lin.rzNeg _ _ _ q28)) _ (@Tropic.Lin.plus q19 q26 _ q22 _
       (@Tropic.Lin.ofNotPromo q19 q26 q22 _ q20 _ (Tropic.spot_intro q19 q26 2 q20 611 rfl rfl) q83) _ q34)) 0 (@Tropic.checked q19 q26 _ 611 rfl rfl) q102 :); have q105 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q104) :); have q106 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q19 q26 1 q22 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 2 q20 611 rfl rfl) q105 q62 (Tropic.Mag.rootMark q19 q37) :);
       have q109 := (fun (q81 : Tropic.Cmp q19 q37 q20 q13) => have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q19 q26 q37 _ (@Tropic.Mag.times q19 q26 q37 _ (@Tropic.Mag.weak q19 q26 q37 q37 q12 _
       (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) q21 _ (Tropic.spot_intro q19 q26 7 q21 611 rfl rfl) (Classical.byContradiction q55) q40 (Tropic.Mag.rootMark q19 q37)) 101) _ (@Tropic.Mag.weak q19 q26 q37 q37 q20 _
       (Tropic.spot_intro q19 q26 2 q20 611 rfl rfl) q13 _ (Tropic.spot_intro q19 q26 4 q13 611 rfl rfl) q81 (@Tropic.Step.cmp_link q19 q37 q22 q20 q105 q62) (Tropic.Mag.rootMark q19 q37))) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q19 q26 5 q24 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) q66 q41 _ (Tropic.Mag.plus _ _ _ _ q82 _ q107) (@Tropic.checked q19 q26 _ 611 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :) :);
       have q110 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q19 q26 4 q13 611 rfl rfl) q109 :); have q115 := (fun (q80 : ¬Tropic.Cmp q19 q37 q20 q23) => have q111 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q19 q26 3 q23 611 rfl rfl) q80 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 4))) q110 (Tropic.Pack.spot (Nat.pow 611 3)) q111 :);
       have q113 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q19 q26 _ q20 _ (Tropic.Lin.rzNeg _ _ _ q29)) _ q112 :); (Tropic.Lin.finish q19 q26 false q20 true (Tropic.Pack.spot (Nat.pow 611 2))
       (Tropic.spot_intro q19 q26 2 q20 611 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 611 3)) (Tropic.Pack.spot (Nat.pow 611 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 611 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 4))) (Tropic.Pack.spot (Nat.pow 611 3)))) q113 0 (@Tropic.checked q19 q26 _ 611 rfl rfl) (Tropic.Step.cmp_link _ q37 _ _ q105 q62) :) :);
       have q116 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115) (Tropic.Step.cmp_link _ q37 _ _ q105 q62) :); have q120 := (fun (q71 : Tropic.Promo q19 false q22 q23) => have q117 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times q19 q26 _ _ q47 101) _ (@Tropic.Mag.plus q19 q26 _ _ (@Tropic.Mag.times q19 q26 _ _ (@Tropic.Mag.weak q19 q26 _ q37 q12 _ (Tropic.spot_intro q19 q26 6 q12 611 rfl rfl) q21 _
       (Tropic.spot_intro q19 q26 7 q21 611 rfl rfl) (Classical.byContradiction q55) q40 (Tropic.Mag.twoMark q19 (Scale.v G))) 101) _ (@Tropic.Mag.weak q19 q26 _ q37 q22 _ (Tropic.spot_intro q19 q26 1 q22 611 rfl rfl) q23 _
       (Tropic.spot_intro q19 q26 3 q23 611 rfl rfl) (@Tropic.Step.promo_cmp q19 q22 q23 _ q71) q62 (Tropic.Mag.twoMark q19 (Scale.v G)))) :); have q118 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q19 q26 _ _
       (@Tropic.Mag.times q19 q26 _ _ (@Tropic.Mag.ofUnit q19 q26 _ _ q42) 100) _ (@Tropic.Mag.ofUnit q19 q26 _ _ (Tropic.Mag.negUnit _ _ _ q57))) _ q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q19 q26 3 q23 611 rfl rfl) _ _ (Tropic.spot_intro q19 q26 5 q24 611 rfl rfl) q79 q116 _ q118 (@Tropic.checked q19 q26 _ 611 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :);
       have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q19 q26 3 q23 611 rfl rfl) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 4))) q70 (Tropic.Pack.spot
       (Nat.pow 611 3)) q121 :); (Tropic.Lin.finish q19 q26 true q22 true (Tropic.Pack.spot (Nat.pow 611 1)) (@Tropic.spot_intro _ _ 1 _ 611 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 611 0)) (Tropic.Pack.spot (Nat.pow 611 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 611 3)) (Tropic.Pack.spot (Nat.pow 611 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 611 4)))))) (Tropic.Pack.spot (Nat.pow 611 0))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 611 4))) (Tropic.Pack.spot (Nat.pow 611 3)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q122) 0 (@Tropic.checked q19 q26 _ 611 rfl rfl) q102 :)
     exact Classical.byContradiction q124)
  unfold δ
  refine (mul_le_mul_of_nonneg_right u (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := a.signal
                                            let q3 := q2 / N a ^ 120
                                            have q4 := @Scale.instIsStrictOrderedRingR G
                                            let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                            have q8 := fun (q6 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@signal_pos G kx C p V a)
                                              (Tropic.Step.sign_cover _ _ q6)
                                            have q9 := Tropic.Step.prod_sign q5 q2 (Tropic.Op.inv q5 (N a ^ 120) :) q3 (Tropic.Op.divRow q5 q2 (N a ^ 120 :)) false false (Classical.byContradiction q8) (@Iff.mpr _ _
                                              (@Tropic.Step.inv_good q5 _ _ rfl _ _) (@Tropic.Step.pow_even q5 _ _ 60 rfl))
                                            exact Classical.byContradiction (fun (q1 : ¬0 ≤ q3) => q1 q9)))).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := N a ^ 101
   let q3 := a.signal
   let q4 := N a ^ 120
   let q5 := q3 / q4
   let q6 := q2 * q5
   let q7 := q3 / N a
   have q9 := @Scale.instIsStrictOrderedRingR G
   let q10 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }
   have q12 := fun (q8 : Tropic.Good q10 false false (Tropic.Step.one q10)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   let q13 := Tropic.Step.two q10
   let q14 := Tropic.Op.inv q10 (N a)
   have q15 := Tropic.spot_intro q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                          Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) 0 (Tropic.Step.one q10) 293 rfl rfl
   have q16 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.ofOne _ _ _ q15)
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q18 := @Iff.mp _ (¬Tropic.Cmp q10 q13 (N a) (Tropic.Step.one q10)) (Iff.refl (¬Growth.Grow 2 (N a) 1)) (And.left (@size G kx C V p a))
   have q19 := Tropic.spot_intro q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                          Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) 1 (N a) 293 rfl rfl
   have q20 := Tropic.spot_intro q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                          Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) 2 q2 293 rfl rfl
   have q21 := Tropic.Mag.ofPow _ _ _ _ q19 _ _ q20 _ (@Eq.refl (Scale.R G) q2) (Tropic.Step.cmp_z _ _ _ _ q18)
   have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q16 18) _ (Tropic.Mag.ofUnit _ _ q13 _ q21)
   have q23 := Tropic.Mag.ofUnit _ _ q13 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofPow q10 _ _ _ q19 q4 _ (@Tropic.spot_intro q10 _ 3 q4 293 rfl rfl) 120 rfl (Tropic.Step.cmp_z _ _ _ _ q18)))
   have q26 := fun (q24 : Tropic.Good q10 false false q4) => Tropic.Step.cmp_z _ _ _ _ q18 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q10 _ q4 119 rfl) q24)
   have q27 := Tropic.spot_intro q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                          Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) 3 q4 293 rfl rfl
   have q28 := Tropic.spot_intro q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                          Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) 4 (Tropic.Op.inv q10 q4) 293 rfl rfl
   have q29 := Tropic.Mag.ofInv _ _ _ _ q27 _ _ q28 (@Eq.refl (Scale.R G) (Tropic.Op.inv q10 q4)) q26
   have q30 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q29)
   let q32 := Tropic.Step.zero q10
   have q34 := fun (q31 : Tropic.Good q10 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q10 true true q3) (Tropic.Op.ltNot q10 q32 q3) (@signal_pos G kx C p V a) (Tropic.Step.of_zero q10 q3 true q31)
   have q37 := fun (q35 : Tropic.Good q10 false false (Tropic.Op.inv q10 q4)) => Tropic.Step.cmp_z _ _ _ _ q18 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q10 _ q4 119 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q4 _ (@Eq.refl (Scale.R G)
     (Tropic.Op.inv q10 q4)) _ _) q35))
   have q38 := Tropic.Step.prod_nz q10 q3 (Tropic.Op.inv q10 q4) q5 (Tropic.Op.divRow q10 q3 q4) q34 q37
   have q39 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q10 _ 5 q3 293 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro q10 _ 6 q5 293 rfl rfl) (Tropic.Op.divRow q10 q3 q4) q38
   have q40 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.ofUnit _ _ q13 _ q39)
   have q41 := Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q23 _ q40)
   have q44 := fun (q42 : Tropic.Good q10 false false q2) => Tropic.Step.cmp_z _ _ _ _ q18 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q10 _ q2 100 (@Eq.refl (Scale.R G) q2)) q42)
   have q45 := Tropic.Mag.ofMul _ _ _ _ q20 _ _ (@Tropic.spot_intro q10 _ 6 q5 293 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 7 q6 293 rfl rfl) rfl (Tropic.Step.prod_nz q10 q2 q5 q6 rfl q44 q38)
   have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q45) _ (@Tropic.Mag.ofUnit q10 _ q13 _ (@Tropic.Mag.ofInv q10 _ _ _ q19 q14 _ (@Tropic.spot_intro q10 _ 8 q14 293 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q18)))
   have q49 := fun (q47 : Tropic.Good q10 false false q14) => Tropic.Step.cmp_z _ _ _ _ q18 (@Iff.mp _ _ (@Tropic.Step.inv_good q10 _ q14 rfl _ _) q47)
   have q50 := Tropic.Step.prod_nz q10 q3 q14 q7 (Tropic.Op.divRow q10 q3 (N a)) q34 q49
   have q51 := Tropic.spot_intro q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                          Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) 5 q3 293 rfl rfl
   have q52 := Tropic.spot_intro q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                          Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) 8 q14 293 rfl rfl
   have q53 := Tropic.spot_intro q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                          Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) 9 q7 293 rfl rfl
   have q54 := Tropic.Mag.ofMul _ _ _ _ q51 _ _ q52 _ _ q53 (Tropic.Op.divRow q10 q3 (N a)) q50
   have q55 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q54)
   have q57 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 10 _ 293 rfl rfl) q7 _ q53 q6 _ (@Tropic.spot_intro q10 _ 7 q6 293 rfl rfl) (@Tropic.Op.subRow q10 q6 q7)))
   have q61 := Tropic.spot_intro q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                          Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) 10 (Tropic.Op.sub q10 q6 q7) 293 rfl rfl
   have q63 := Tropic.spot_intro q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                          Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) 7 q6 293 rfl rfl
   have q68 := fun (q66 : ¬Tropic.Good q10 true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q10 true true q3) (Tropic.Op.ltNot q10 q32 q3) (@signal_pos G kx C p V a) (Tropic.Step.sign_cover _ _ q66)
   have q69 := Tropic.Step.inv_good q10 (N a) q14 rfl true false
   have q72 := fun (q70 : ¬Tropic.Good q10 true false q2) => @Iff.mp (0 < N a) (¬Tropic.Good q10 true true (N a)) (Tropic.Op.ltNot q10 q32 (N a)) (And.right (@size G kx C V p a)) (@Iff.mp _ _ (@Tropic.Step.pow_odd q10 _ q2 50 (@Eq.refl
     (Scale.R G) q2) _) (@Tropic.Step.sign_cover q10 q2 q70))
   have q73 := Iff.mp (Tropic.Step.pow_odd q10 (N a) q2 50 rfl false) (Classical.byContradiction q72)
   have q74 := Tropic.Step.prod_sign q10 q3 q14 q7 (Tropic.Op.divRow q10 q3 (N a)) false false (Classical.byContradiction q68) (Iff.mpr q69 q73)
   have q76 := fun (q65 : Tropic.Good q10 true true q7) => Tropic.Step.prod_nz q10 q3 q14 q7 (Tropic.Op.divRow q10 q3 (N a)) q34 q49 (Tropic.Step.sign_zero _ _ q74 q65)
   have q82 := Tropic.checked q10 ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h =>
                                       Tropic.Op.inv q10 q4))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h =>
     Tropic.Op.sub q10 q6 q7))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 293 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 293 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 293 0)) 18) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 293 1)) 101) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 293 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 293 1)) 120) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 293 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 293 3)) (Tropic.Pack.spot
     (Nat.pow 293 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 293 5)) (Tropic.Pack.spot (Nat.pow 293 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 293 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 293 2)) (Tropic.Pack.spot (Nat.pow 293 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 293 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 293 1)) (Tropic.Pack.spot
     (Nat.pow 293 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 293 5)) (Tropic.Pack.spot (Nat.pow 293 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 293 9))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 293 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 293 0)))) 17) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 293 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 293 9))))))))) 293 rfl rfl
   have q84 := fun (q1 : ¬q6 ≤ q7) => have q60 := (fun (q58 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q6 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q6 q7) (@Tropic.Step.sign_cover q10 _ q58)) :);
     have q62 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q61 (Classical.byContradiction q60) :); have q78 := (fun (q56 : ¬Tropic.Cmp q10 q13 q7 q6) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 293 7)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q63 q56) (Tropic.Pack.spot (Nat.pow 293 10)) q62 :); (Tropic.Lin.finish q10
     ({ base := 293, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h => Tropic.Op.inv q10 q4)))
          (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q14) (Tropic.fork q10 9 (fun h => q7) fun h => Tropic.Op.sub q10 q6 q7))) }) true q7 true
     (Tropic.Pack.spot (Nat.pow 293 9)) q53 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 293 10)) (Tropic.Pack.spot (Nat.pow 293 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 293 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 293 7))) (Tropic.Pack.spot (Nat.pow 293 10)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q64) 0 (@Tropic.checked q10 _ _ 293 rfl rfl) q76 :) :);
     have q79 := (Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ (@Tropic.spot_intro q10 _ 7 q6 293 rfl rfl) (Classical.byContradiction q78) q50 (Tropic.Mag.rootMark q10 q13) :); have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 _ q13 _
     (@Tropic.Mag.strong q10 _ q13 q13 _ _ q15 _ _ q19 q18 q12) 17) _ q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q55 _ q80) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q19 q18 q12 _
     (Tropic.Mag.plus _ _ _ _ q41 _ q81) q82 :); (Tropic.Mag.finish _ _ q83 :)
   exact Classical.byContradiction q84)

end Cube
end OAI.NumberTheory.EllipticRank.FW
