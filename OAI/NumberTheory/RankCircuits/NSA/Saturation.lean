-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import Mathlib.Data.Fintype.Lattice
public import OAI.NumberTheory.RankCircuits.NSA.Algebra
public import OAI.NumberTheory.RankCircuits.NSA.Legal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Countable saturation
-/

open ShelfModel GermKit in
theorem extend_fixed {α : Type u} (x : ℕ → Hy α) :
    ∃ f : ℕˢ ⟶ᵢ fixed α, ∀ n, f (std n) = x n := by
  obtain ⟨j,hj⟩ := Stage.sequence_bound (fun n => support (germEquiv _ (x n)))
  choose a ha using (fun n => support_le (hj n))
  have h : Rep j (ℕˢ ⟶ᵢ fixed α) (fun _ => ℕ → α) := by (set_option backward.isDefEq.respectTransparency false in
                                                         have q1 := Transfer.Prog.models_push _ (fun ρ => Type) (U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty j) (@Transfer.tr_std j Type ℕ)
                                                         have q2 := Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q1 (@Transfer.tr_std j (Type u) α)
                                                         exact Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q2)
  obtain ⟨f,hf⟩ := h.exists_represented (fun i n => a n i)
  refine ⟨f, fun n => ?_⟩
  refine Rep.unique ?_ (rep_hy.mpr (ha n).symm)
  (set_option backward.isDefEq.respectTransparency false in
   have q1 := Transfer.Prog.models_push _ (fun ρ => Type) (U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty j) (@Transfer.tr_std j Type ℕ)
   have q2 := Transfer.Prog.models_push _ (fun ρ => Type u) (U.standard (Type u)) _ (fixed α) _ (fun i => α) q1 (@Transfer.tr_std j (Type u) α)
   have q3 := Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed α)) _ f _ (fun i n => a n i) q2 hf
   have q4 := Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ (std n) _ (fun i => n) q3 (@Transfer.tr_std j ℕ n)
   exact Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed α) f (std n)) _ q4)

theorem extend_seq {I : Obj.{u}} (x : ℕ → I) :
    ∃ f : ℕˢ ⟶ᵢ I, ∀ n, f (std n) = x n := by
  obtain ⟨g,hg⟩ := extend_fixed fun n => ibox (x n)
  obtain ⟨f,h⟩ : ∃ f : ℕˢ ⟶ᵢ I, ∀ n a, g n = ibox a → f n = a := by
    have h := x 0
    revert h
    (suffices q0 : ∀ {I : Type u} (g : ℕ → GermKit.D) (h : I), ∃ (f : ℕ → I), ∀ (n : ℕ) (a : I), g n = { type := I, val := a } → f n = a from (by
        set_option backward.isDefEq.respectTransparency false in
        have q60 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
          have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) (GermKit.U.standard (Type (u + 1))) _ (fixed GermKit.D) _ (fun i => GermKit.D) q4 (@Transfer.tr_std q1 (Type (u + 1)) GermKit.D) :);
          have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q58 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q56 := (fun (q7 : ShelfModel.Sample → ℕ → GermKit.D) (q8 : Rep q1 g q7) =>
          have q51 := (fun (q9 : Obj.El I) (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i)) (q12 : Rep q10.stage q9 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
          (fun i => ℕ) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type ℕ) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q10.run i)) q13
          (Rep.reidx q3 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q49 := (fun (q16 : Obj.El (Arr (fixed ℕ) I)) (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → ℕ → q2 (q10.run
          (q17.run i))) (q19 : Rep q17.stage q16 q18) => have q47 := (fun (q20 : Obj.El (fixed ℕ)) (q21 : Reidx q17.stage) (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q21.stage q20 q22) => have q28 := (@ieval._proof_1 (fixed ℕ)
          (fixed GermKit.D) g q20 :); have q45 := (fun (q24 : Obj.El I) (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q2 (q10.run (q17.run (q21.run (q25.run i))))) (q27 : Rep q25.stage q24 q26) => have q29 := (Rep.reidx
          (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q17) q21) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q25.stage)
          (@Transfer.tr_std q25.stage Type ℕ) :); have q31 := (@Transfer.tr_std q25.stage (Type (u + 1)) GermKit.D :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) (GermKit.U.standard (Type (u + 1))) _
          (fixed GermKit.D) _ (fun i => GermKit.D) q30 q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (fixed GermKit.D)) _ g _ (fun i => q7 (q10.run (q17.run (q21.run (q25.run i))))) q32 q29 :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q20 _ (fun i => q22 (q25.run i)) q33 (Rep.reidx q23 q25) :); have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q21) q25 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q10.run (q17.run (q21.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q35 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q24 _ q26 q36 q27 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 I q24) _ q37 :); have q39 := (Transfer.tr_eq _ _ (ieval g q20) (ibox q24) _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q34) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q10.run (q17.run (q21.run (q25.run i))))) q30 q35 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) I) _ q16 _ (fun i => q18 (q21.run (q25.run i))) q40 (Rep.reidx (Rep.reidx q19 q21) q25) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
          (fixed ℕ) _ q20 _ (fun i => q22 (q25.run i)) q41 (Rep.reidx q23 q25) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) I q16 q20) _ q42 :); (Transfer.tr_arrow _ _ _ _ q39 (Transfer.tr_eq _ _
          (ieval q16 q20) _ _ _ q43 q27) :) :); (Transfer.tr_all _ _ (fun a => ieval g q20 = ibox a → ieval q16 q20 = a) (fun i a => q7 (q10.run (q17.run (q21.run i))) (q22 i) = { type := q2 (q10.run (q17.run (q21.run i))), val := a } → q18
          (q21.run i) (q22 i) = a) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q21) q45 :) :); (Transfer.tr_all _ _ (fun n => ∀ (a : Obj.El I), ieval g n = ibox a → ieval q16 n = a) (fun i n => ∀ (a : q2 (q10.run (q17.run i))), q7
          (q10.run (q17.run i)) n = { type := q2 (q10.run (q17.run i)), val := a } → q18 i n = a) (@Transfer.tr_std q17.stage Type ℕ) q47 :) :); (@Transfer.tr_ex q10.stage (Arr (fixed ℕ) I) (fun i => ℕ → q2 (q10.run i)) (fun f =>
          ∀ (n : Obj.El (fixed ℕ)) (a : Obj.El I), ieval g n = ibox a → ieval f n = a) (fun i f => ∀ (n : ℕ) (a : q2 (q10.run i)), q7 (q10.run i) n = { type := q2 (q10.run i), val := a } → f n = a) q15 q49 :) :);
          have q52 := (Transfer.tr_all _ _ (fun h => ∃ f, ∀ (n : Obj.El (fixed ℕ)) (a : Obj.El I), ieval g n = ibox a → ieval f n = a) (fun (i : ShelfModel.Sample) (h : q2 i) => ∃ (f : ℕ → q2 i), ∀ (n : ℕ)
          (a : q2 i), q7 i n = { type := q2 i, val := a } → f n = a) q3 q51 :); have q54 := (fun (q53 : ShelfModel.Sample) => @q0 (q2 q53) (q7 q53) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q52 q54) :) :);
          (Transfer.dischargeFixed _ _ (Arr (fixed ℕ) (fixed GermKit.D)) _ _ q6 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q58 :)
        exact Transfer.doneClose _ _ q60); clear I x g hg; intro I g)
    classical
    intro h
    exact ⟨fun n => if e : (g n).type = I then cast e (g n).val else h,by
      intro n a e
      dsimp only
      rw [e, dif_pos rfl]; rfl⟩
  exact ⟨f,fun n => h _ _ (hg n)⟩


theorem idx_large (n : ℕ) : std n ≤ idx := by
  have h : (std n ≤ idx) ↔ atIndex (n ≤ ·) idx := by (suffices q0 : ∀ (capture : ℕ), n ≤ capture ↔ (fun x => n ≤ x) capture from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q12 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) (@Transfer.Prog.models_empty q1)
                                                           (@Transfer.tr_std q1 ℕ n) :); have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 idx q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ idx _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q7 := (Transfer.tr_iff _ (atIndex (fun x => n ≤ x) idx) _ _ q6
                                                           (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q9 := (Transfer.finish _ _ q7 (fun
                                                           (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                                         exact Transfer.doneClose _ _ q12); intro capture); rfl
  exact h.mpr ((atIndex_idx _).mpr (ShelfModel.idx_ge (fun _ => n)))

theorem horizonN_gt (n : ℕ) : std n < horizonN := by
  have h : idx ≤ horizonN := by unfold horizonN; (suffices q0 : ∀ (capture : ℕ), capture ≤ max capture (horizonCount capture) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 idx q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2
                                                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => max ρ.2
                                                       (horizonCount ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty idx) (fixed ℕ) horizonN._proof_1) _ (fun i => max (q2 i) (horizonCount (q2 i))) q4
                                                       (@Transfer.Prog.rep_read q1 _ _ _ _ _ horizonN._proof_1 _ q4) :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ q6 (fun
                                                       (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                                     exact Transfer.doneClose _ _ q11); intro capture); exact le_max_left ..
  exact ((show std n < std (n+1) by (suffices q0 : n < n + 1 from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                        have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ n)
                                        have q3 := @Transfer.tr_std ShelfModel.Stage.first ℕ (n + 1)
                                        have q4 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (n + 1)) _ (fun i => n + 1) q2 q3
                                        have q5 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q4
                                        exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); omega).trans_le (idx_large (n+1))).trans_le h

instance : Testable (HFin horizonN) :=
  ⟨inferInstance,1,by rw [hcard_hFin]; (suffices q0 : ∀ (capture : ℕ), capture ≤ capture ^ 1 from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q4 := (Transfer.Prog.tr_readProp _ ((fun ρ =>
                                             ρ.1.2 ≤ ρ.2 ^ 1 : ((_ : (_ : PUnit.{1}) × ℕ) × ℕ → Prop)) :) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                             (@Transfer.Prog.models_empty q1) q3) q3) :); have q6 := (Transfer.finish (underN horizonN horizonN 1) _ q4 (fun (q5 : ShelfModel.Sample) => q0 (q2 q5)) :); (Transfer.doneBase q1 _ q6 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :)
                                           exact Transfer.doneClose _ _ q9); intro capture); simp⟩

set_option maxHeartbeats 4000000 in
private theorem idx_std (n : ℕ) : ∃ i : HFin horizonN, hval i = std n := by
  have h := horizonN_gt n
  (suffices q0 : ∀ (capture : ℕ), n < capture → ∃ (i : Fin capture), i.val = n from (by
      set_option backward.isDefEq.respectTransparency false in
      have q24 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ n) :); have q22 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
        have q21 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), n < q2 (q7.run i)) => have q17 := (fun (q9 : Obj.El (HFin horizonN)) (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q7.run (q10.run i))))
        (q12 : Rep q10.stage q9 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin horizonN) _ q9 _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 horizonN q9) _ q14 :); (Transfer.tr_eq _ _ (hval q9) _ _ _ q15
        (@Transfer.tr_std q10.stage ℕ n) :) :); have q18 := (Transfer.tr_ex (HFin horizonN) _ (fun i => hval i = std n) (fun i i_1 => i_1.val = n) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q7))) q17 :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0 _ (q8 q19)) :); (Transfer.doneBase q7.stage _ q20 :) :);
        (Transfer.dischargeProof _ _ _ h _ q6 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
      exact Transfer.doneClose _ _ q24); clear h; intro capture h)
  exact ⟨⟨n,h⟩,rfl⟩

theorem overspill {p : ℕˢ → Prop} (hp : Legal p) (h : ∀ n, p (std n)) :
    ∃ k, p k ∧ ∀ n, std n ≤ k := by
  obtain ⟨P,e⟩ := (show Legal (fun i : HFin horizonN => p (hval i)) by exact fun I => plot_fun fun J r x a => Plot.app (hp J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) J) ‹Plot x›))).predicate
  have b n : ∃ i, i ∈ P ∧ hval i = std n := by
    obtain ⟨i,a⟩ := idx_std n
    exact ⟨i,(e _).mp (show p (hval i) from a.symm ▸ h n),a⟩
  obtain ⟨i,hi,m⟩ : ∃ i, i ∈ P ∧ ∀ j, j ∈ P → hval j ≤ hval i := by
    obtain ⟨k,hk,_⟩ := b 0
    (suffices q0 : ∀ (capture : ℕ) (P : Fin capture → Prop) (k : Fin capture), P k → ∃ i, P i ∧ ∀ (j : Fin capture), P j → j.val ≤ i.val from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q5 := HFin horizonN
        let q9 := fixed Prop
        let q22 := Arr q5 q9
        have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 i))
          (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q8 (@Transfer.tr_std q1 Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q10 :); have q72 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Fin (q2 (q12.run i)) → Prop) (q14 : Rep q12.stage P q13) => have q70 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → Fin
          (q2 (q12.run (q15.run i)))) (q17 : Rep q15.stage k q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
          (Rep.reidx q3 q12) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q12.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q20 (@Transfer.tr_std q15.stage Type Prop) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q22 _ P _ (fun i => q13 (q15.run i)) q21 (Rep.reidx q14 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q5 _ k _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q5 q9 P k) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval P k) _ (fun i => q13 (q15.run i) (q16 i)) (@Transfer.Prog.models_empty q15.stage) q25 :);
          have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q26 :); have q69 := (fun (q28 : Reidx q15.stage) (q29 : ∀ (i : ShelfModel.Sample), q13 (q15.run (q28.run i)) (q16 (q28.run i))) => have q64 := (fun (q30 : Obj.El q5)
          (q31 : Reidx q28.stage) (q32 : (i : ShelfModel.Sample) → Fin (q2 (q12.run (q15.run (q28.run (q31.run i)))))) (q33 : Rep q31.stage q30 q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q15) q28) q31 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q12.run (q15.run (q28.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q12.run (q15.run (q28.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) q36 :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q37 (@Transfer.tr_std q31.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ P _ (fun i => q13 (q15.run
          (q28.run (q31.run i)))) q38 (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (Rep.reidx q14 q15) q28) q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q5 _ q30 _ q32 q39 q33 :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 q9 P q30) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval P q30) _ (fun i => q13 (q15.run (q28.run (q31.run i))) (q32 i))
          (@Transfer.Prog.models_empty q31.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q62 := (fun (q44 : Obj.El q5) (q45 : Reidx q31.stage) (q46 : (i : ShelfModel.Sample) → Fin (q2 (q12.run
          (q15.run (q28.run (q31.run (q45.run i))))))) (q47 : Rep q45.stage q44 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q12.run (q15.run (q28.run (q31.run (q45.run i)))))))
          (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ _ _ _ _ q34 q45))) :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Prop) q48 (@Transfer.tr_std q45.stage Type Prop) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ P _ (fun i => q13 (q15.run
          (q28.run (q31.run (q45.run i))))) q49 (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (Rep.reidx q14 q15) q28) q31) q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q5 _ q44 _ q46 q50 q47 :);
          have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 q9 P q44) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval P q44) _ (fun i => q13 (q15.run (q28.run (q31.run (q45.run i)))) (q46 i))
          (@Transfer.Prog.models_empty q45.stage) q52 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q12.run (q15.run
          (q28.run (q31.run (q45.run i)))))) (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ _ _ _ _ q34 q45) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q5 _ q44 _ q46 q55 q47 :);
          have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 horizonN q44) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q44) _ (fun i => (q46 i).val)
          (@Transfer.Prog.models_empty q45.stage) q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 horizonN q30) _ (@Transfer.Prog.models_push _ _ _ q5 _ q30 _ _ q55 (@Rep.reidx _ q5 _ q30 q32 q33 q45)) :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q30) _ (fun i => (q32 (q45.run i)).val) q58 q59 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q60 :); (Transfer.tr_arrow
          (q44 ∈ P) _ _ _ q54 q61 :) :); have q63 := (Transfer.tr_all q5 _ (fun j => j ∈ P → hval j ≤ hval q30) (fun i j => q13 (q15.run (q28.run (q31.run i))) j → j.val ≤ (q32 i).val) q36 q62 :); (Transfer.tr_and
          (q30 ∈ P) _ _ _ q43 q63 :) :); have q65 := (Transfer.tr_ex q5 _ (fun i => i ∈ P ∧ ∀ j ∈ P, hval j ≤ hval i) (fun i i_1 => q13 (q15.run (q28.run i)) i_1 ∧ ∀ (j : Fin (q2 (q12.run (q15.run (q28.run i))))), q13 (q15.run
          (q28.run i)) j → j.val ≤ i_1.val) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q12) q15) q28))) q64 :);
          have q67 := (fun (q66 : ShelfModel.Sample) => q0 _ _ _ (q29 q66) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q65 q67) :) :); (Transfer.dischargeProof _ _ _ hk _ q27 q69 :) :); (Transfer.discharge _ _ q5 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q12))) q70 :) :); (Transfer.discharge _ _ (IPred q5) _ _ q11 q72 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q73 :)
        exact Transfer.doneClose _ _ q75); rename_i qc0; clear P e b k hk qc0; intro capture P k hk)
    have : Nonempty (Subtype P) := ⟨k,hk⟩
    obtain ⟨i,h⟩ := Finite.exists_max (fun i : Subtype P => i.val.val)
    exact ⟨i,i.property,fun j hj => h ⟨j,hj⟩⟩
  refine ⟨hval i,(e _).mpr hi, fun n => ?_⟩
  obtain ⟨j,hj,a⟩ := b n
  exact a ▸ m j hj

theorem initial_std {n : ℕ} {k : ℕˢ} (h : k ≤ std n) :
    ∃ m ≤ n, k = std m := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    (suffices q0 : ∀ {k : ℕ}, k ≤ 0 → k = 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i => 0) q4 (@Transfer.tr_std q1 ℕ 0) :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q12 := (fun (q7 : Reidx q1)
          (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) ≤ 0) => have q9 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q7) (@Transfer.tr_std q7.stage ℕ 0) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0
          (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
        exact Transfer.doneClose _ _ q15); clear k h; intro k h); exact Nat.eq_zero_of_le_zero h
  | succ n ih =>
    rcases h.lt_or_eq with h|h
    · obtain ⟨m,hm,e⟩ := ih (by (suffices q0 : ∀ {x6 : ℕ}, (@LT.lt ℕ Nat.instPartialOrder.toLT x6 (n + 1)) → x6 ≤ n from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (n + 1)) _ (fun i => n + 1) q4 (@Transfer.tr_std q1 ℕ (n + 1)) :);
                                      have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q14 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) < n + 1) =>
                                      have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q10 := (Transfer.Prog.models_push _
                                      (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) q9 (@Transfer.tr_std q7.stage ℕ n) :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q13 := (Transfer.finish _ _ q11
                                      (fun (q12 : ShelfModel.Sample) => q0 (q8 q12)) :); (Transfer.doneBase q7.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q14 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                    exact Transfer.doneClose _ _ q17); rename_i qc0; clear k ih qc0 h; intro k h); omega)
      exact ⟨m,by omega,e⟩
    · exact ⟨_,le_rfl,h⟩


theorem saturation_ipred {I : Obj} (P : ℕ → IPred I)
    (h : ∀ n, ∃ x, ∀ m ≤ n, x ∈ P m) :
    ∃ x, ∀ m, x ∈ P m := by
  obtain ⟨p,e⟩ := extend_seq P
  let q (n : ℕˢ) : Prop := ∃ x, ∀ m ≤ n, x ∈ p m
  have hq : Legal q := by
    have : q = (fun n : ℕˢ => Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × Type _) × ℕ) × (ℕ → (delta% (delta% ρ.1).2) → Prop)) (fun ρ => ∃ x, ∀ m ≤ (delta% (delta% ρ.1).2), (delta% ρ.2) m x) (Transfer.Prog.push
      ((_ : (_ : PUnit.{1}) × Type _) × ℕ) (fun ρ => ℕ → (delta% (delta% ρ.1).2) → Prop) (Arr (fixed ℕ) (IPred I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
      (GermKit.U.standard (Type _)) Transfer.Prog.empty I) n) p)) := by
      funext n; apply propext; (suffices qqq0 : ∀ {I : Type u_1} (n : ℕ) (p : ℕ → I → Prop), (∃ x, ∀ m ≤ n, p m x) ↔ ∃ x, ∀ m ≤ n, p m x from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have qq59 := fun (qq1 : ShelfModel.Stage) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty qq1)
                                     (@Transfer.tr_std qq1 Type ℕ) :); have qq57 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                     (Type u_1)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq7
                                     (@Transfer.tr_std qq1 Type Prop) :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq8 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                     (Type u_1)) _ (IPred I) _ (fun i => qq2 i → Prop) qq6 qq9 :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq10 :); have qq55 := (fun (qq4 : ShelfModel.Sample → ℕ)
                                     (qq5 : Rep qq1 n qq4) => have qq53 := (fun (qq12 : Reidx qq1) (qq13 : (i : ShelfModel.Sample) → ℕ → qq2 (qq12.run i) → Prop) (qq14 : Rep qq12.stage p qq13) => have qq43 := (fun (qq15 : Obj.El I)
                                     (qq16 : Reidx qq12.stage) (qq17 : (i : ShelfModel.Sample) → qq2 (qq12.run (qq16.run i))) (qq18 : Rep qq16.stage qq15 qq17) => have qq41 := (fun (qq19 : Obj.El (fixed ℕ)) (qq20 : Reidx qq16.stage)
                                     (qq21 : ShelfModel.Sample → ℕ) (qq22 : Rep qq20.stage qq19 qq21) => have qq23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq19 _ qq21 (@Transfer.Prog.models_empty qq20.stage) qq22 :);
                                     have qq24 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq12) qq16) qq20 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq4 (qq12.run (qq16.run
                                     (qq20.run i)))) qq23 qq24 :); have qq26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq25 :); have qq27 := (@ieval._proof_1 I (fixed Prop) (ieval p qq19) qq15 :); have qq28 := (Rep.reidx
                                     (Rep.reidx (Rep.reidx qq3 qq12) qq16) qq20 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq12.run (qq16.run (qq20.run i))))
                                     (@Transfer.Prog.models_empty qq20.stage) qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq29
                                     (@Transfer.tr_std qq20.stage Type Prop) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty qq20.stage)
                                     (@Transfer.tr_std qq20.stage Type ℕ) :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (IPred I) _ (fun i => qq2 (qq12.run (qq16.run
                                     (qq20.run i))) → Prop) qq31 (@Transfer.Prog.rep_readType _ _ _ _ _ qq30) :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) (IPred I)) _ p _ (fun i => qq13 (qq16.run
                                     (qq20.run i))) qq32 (Rep.reidx (Rep.reidx qq14 qq16) qq20) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ qq19 _ qq21 qq33 qq22 :);
                                     have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (IPred I) p qq19) _ qq34 :); have qq36 := (@Transfer.Prog.models_push qq20.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type)
                                     (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
                                     (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (fixed Prop)) (ieval p qq19) (fun i => ⟨⟨PUnit.unit, qq2 (qq12.run (qq16.run (qq20.run i)))⟩, Prop⟩) (fun i => qq13 (qq16.run (qq20.run i))
                                     (qq21 i)) qq30 qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq15 _ (fun i => qq17 (qq20.run i)) qq36 (Rep.reidx qq18 qq20) :); have qq38 := (Transfer.Prog.models_push _
                                     (fun ρ => Prop) (fixed Prop) _ (ieval (ieval p qq19) qq15) _ (fun i => qq13 (qq16.run (qq20.run i)) (qq21 i) (qq17 (qq20.run i))) (@Transfer.Prog.models_empty qq20.stage)
                                     (Transfer.Prog.rep_read _ _ _ _ _ qq27 _ qq37) :); have qq39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq38 :); (Transfer.tr_arrow _ (qq15 ∈ ieval p qq19) _ _ qq26 qq39 :) :);
                                     (Transfer.tr_all _ _ (fun m => m ≤ n → qq15 ∈ ieval p m) (fun i m => m ≤ qq4 (qq12.run (qq16.run i)) → qq13 (qq16.run i) m (qq17 i)) (@Transfer.tr_std qq16.stage Type ℕ) qq41 :) :);
                                     have qq44 := (Transfer.tr_ex _ _ (fun x => ∀ m ≤ n, x ∈ ieval p m) (fun i x => ∀ m ≤ qq4 (qq12.run i), qq13 i m x) (Rep.reidx qq3 qq12) qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq12.run i)) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx qq3 qq12) :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ n _ (fun i => qq4 (qq12.run i)) qq45 (Rep.reidx qq5 qq12) :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.2 → Prop) (Arr (fixed ℕ) (IPred I)) _ p _ qq13 qq46 qq14 :);
                                     have qq48 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ x, ∀ m ≤ ρ.1.2, ρ.2 m x) _ _ qq47 :); have qq51 := (fun (qq49 : ShelfModel.Sample) => @qqq0 (qq2 (qq12.run qq49)) (qq4 (qq12.run qq49))
                                     (qq13 qq49) :); have qq52 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ qq44 qq48) qq51 :); (Transfer.doneBase qq12.stage _ qq52 :) :); (Transfer.discharge _ _ (Arr (fixed ℕ)
                                     (IPred I)) _ _ qq11 qq53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq57 :)
                                   exact Transfer.doneClose _ _ qq59); clear I P h p e q n; intro I n p); rfl
    rw [this]
    exact fun I_1 =>
            plot_fun fun J r x a =>
              Transfer.Prog.plot_readProp ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × ℕ) × (ℕ → ρ.1.2 → Prop))
                (fun ρ => ∃ x, ∀ m ≤ ρ.1.2, ρ.2 m x)
                (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u_1) × ℕ) (fun ρ => ℕ → ρ.1.2 → Prop)
                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ℕ)
                    (legal_auto
                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1))
                        Transfer.Prog.empty I)
                      J)
                    ‹Plot x›)
                  (legal_auto p J))
  have h₁ (n) : q (std n) := by
    obtain ⟨x,hx⟩ := h n
    refine ⟨x,fun m hm => ?_⟩
    obtain ⟨m,hm',rfl⟩ := initial_std hm
    rw [e]; exact hx _ hm'
  obtain ⟨k,⟨x,hx⟩,hk⟩ := overspill hq h₁
  exact ⟨x,fun m => e m ▸ hx _ (hk m)⟩

private theorem sat_small {I : Obj} [Testable I]
    (P : ℕ → I → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) :
    ∃ x, ∀ m, P m x := by
  simpa only [mem_ppred (hp _)] using saturation_ipred (fun m => ppred (P m))
    (by simpa only [mem_ppred (hp _)])


theorem saturation {I : Obj}
    (P : ℕ → I → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) :
    ∃ x, ∀ m, P m x := by
  choose a ha using h
  obtain ⟨f,hf⟩ := extend_seq a
  obtain ⟨i,hi⟩ := sat_small (fun n (i : HFin horizonN) => P n (f (hval i)))
    (fun n => by exact fun I_1 => plot_fun fun J r x a => Plot.app (hp n J) (Plot.app (legal_ieval_const f J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) J) ‹Plot x›)))) (fun n => by
      obtain ⟨i,e⟩ := idx_std n
      exact ⟨i,fun m hm => by rw [e,hf]; exact ha n m hm⟩)
  exact ⟨_,hi⟩

end OAI.NumberTheory.RankCircuits.NSA
