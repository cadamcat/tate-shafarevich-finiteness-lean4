-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Wear.Paint
public import OAI.NumberTheory.ShaFiniteness.Initial.GaugeBook

/-!
# Transport of a layer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.GaugeBook
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Play
variable {u : Play} {S : Square u.d} {P : RCPortal u.venue S.W} (b : GaugeBook u S P)
  (hm : S.menu = ⊤) (s : S.menu)

theorem cut_play (T : u.d.Bop) (X) :
    (b.slip s).cold.cut ((u.playX (lip s.val) T).image X) =
    ((S.slot s).act T).map ((b.slip s).cold.cut X) := by
  rw [(b.slip s).cold.cut_image (b.slip s).cold, (b.slip s).playX]

include hm
theorem cut_clip (v : Option Stamp) (hv : ∀ t, v = some t → t.Thin s.val) :
    (b.slip s).cold.cut (u.clip s.val (depth u.d (std v))) = S.suffix s v := by
  cases v with
  | none =>
    rw [show depth u.d (std none) = 0 by unfold depth; (suffices q0 : ∀ (capture : ℕ), @Eq ℕ ((fun v => Option.elim v 0 fun t => Stamp.m t capture) none) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           let q4 := fixed (Option Stamp)
                                                           have q5 := depth._proof_1 u.d
                                                           let q6 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Option Stamp → ℕ) (fun ρ v => Option.elim v 0 fun t => Stamp.m t ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                             (fixed ℕ) Transfer.Prog.empty u.d.n) (Arr q4 (fixed ℕ)) q5
                                                           have q18 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Option Stamp)
                                                             (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Option Stamp)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
                                                             (fun i => ℕ) q7 (@Transfer.tr_std q1 Type ℕ) :); have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 u.d.n q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                             (fixed ℕ) _ u.d.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q4 (fixed ℕ)) _ q6 _ (fun i v =>
                                                             Option.elim v 0 fun t => Stamp.m t (q2 i)) q8 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q9) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ (std none) _
                                                             (fun i => none) q10 (@Transfer.tr_std q1 (Option Stamp) none) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 (fixed ℕ) q6 (std none)) _ q11 :);
                                                             have q13 := (Transfer.tr_eq _ _ (ieval q6 (std none)) _ _ _ q12 (@Transfer.tr_std q1 ℕ 0) :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0
                                                             (q2 q14)) :); (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
                                                           exact Transfer.doneClose _ _ q18); intro capture); rfl,
      u.clip_zero, (b.slip s).cold.cut_top]
    rfl
  | some w =>
    let t : S.menu := ⟨w, hm.symm ▸ Menu.mem_top _⟩
    have h : t.val.Thin s.val := hv w rfl
    rw [show depth u.d (std (some w)) = (lip t.val).m u.z.n by unfold depth; (suffices q0 : ∀ (capture : ℕ), (fun v => Option.elim v 0 fun t => Stamp.m t capture) (some w) = Stamp.m t.val capture from (by
                                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                                 let q4 := fixed (Option Stamp)
                                                                                 have q5 := depth._proof_1 u.d
                                                                                 let q6 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Option Stamp → ℕ) (fun ρ v => Option.elim v 0 fun t => Stamp.m t ρ.2)
                                                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty u.d.n) (Arr q4 (fixed ℕ)) q5
                                                                                 let q13 := (z u).n
                                                                                 have q20 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Option Stamp)
                                                                                   (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Option Stamp)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q7 (@Transfer.tr_std q1 Type ℕ) :); have q18 := (fun (q2 : ShelfModel.Sample → ℕ)
                                                                                   (q3 : Rep q1 u.d.n q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ u.d.n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                   have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q4 (fixed ℕ)) _ q6 _ (fun i v => Option.elim v 0 fun t => Stamp.m t (q2 i)) q8
                                                                                   (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q9) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ (std (some w)) _ (fun i => some w) q10
                                                                                   (@Transfer.tr_std q1 (Option Stamp) (some w)) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 (fixed ℕ) q6 (std (some w))) _ q11 :);
                                                                                   have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (lip t.val) q13) _ (@Transfer.Prog.models_push q1 _ _ _ _ q13 _ q2
                                                                                   (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _)) q3) :); have q15 := (Transfer.tr_eq _ _
                                                                                   (ieval q6 (std (some w))) (Slot.m (lip t.val) q13) _ _ q12 q14 :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => q0 (q2 q16)) :);
                                                                                   (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                                                                 exact Transfer.doneClose _ _ q20); intro capture); rfl,
      u.clip_thin h, S.suffix_some s h, (b.slip s).cold.cut_ker (b.slip t).cold, b.res h]

theorem cut_shadow {ι : Type} [Fintype ι] (A : Layer u.d s.val ι) :
    (b.slip s).cold.cut (u.shadow A) = S.curtain s A := by
  classical
  have e (t : Finset ι) (X : ι → (u.z.X (lip s.val)).Sub) :
      (b.slip s).cold.cut (t.sup X) = t.sup (fun i => (b.slip s).cold.cut (X i)) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sup_empty,Finset.sup_empty,(b.slip s).cold.cut_bot]
    | insert _ _ _ ih => rw [Finset.sup_insert,Finset.sup_insert,(b.slip s).cold.cut_sup,ih]
  rw [shadow,e,Finset.sup_eq_iSup,Square.curtain,Cabinet.web]
  exact iSup_congr fun i => by
    rw [iSup_pos (Finset.mem_univ i), shade, b.cut_play, b.cut_clip hm s _ (A.thin i)]

end OAI.NumberTheory.ShaFiniteness.Init.GaugeBook
