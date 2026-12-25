-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Bench

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

open Classical

namespace Params
variable (z : Params)

abbrev Selector (k n : ℕˢ) :=
  (fixed (Fin 4)) ×ᵢ z.paddles ×ᵢ HFin k ×ᵢ Bench.Row n ×ᵢ z.Ports

/-- Index into synchronization test menu; `k` controls bit counts and `n` is for slot mesh. -/
abbrev Guards (k n) := z.Selector k n ×ᵢ z.Ports

instance : Nonempty z.Ports := by (suffices q0 : ∀ (capture : ℝ), Nonempty (Fin (⌈capture ^ 2⌉₊ + 2)) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (loft z) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (loft z) _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (ports._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ports z) _ (fun i =>
                                        ⌈q2 i ^ 2⌉₊ + 2) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q9 := (Transfer.finish _ _ (Transfer.tr_nonempty (Ports z) _ q7)
                                        (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q10 :)
                                      exact Transfer.doneClose _ _ q12); intro capture); exact ⟨⟨0,by omega⟩⟩
instance : Nonempty z.paddles := by (suffices q0 : ∀ (capture : Type) (capture_1 : StationField), Nonempty (Fin (Nat.log 2 (Nat.card (capture × Arch capture_1.K)) + 1) × Bool × Bool × Bool) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 z.L q2) => have q18 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) =>
                                          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (depth._proof_1 z) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                          (@Transfer.Prog.models_empty q1) q3) q5) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (depth z) _ (fun i => Nat.log 2 (Nat.card (q2 i × Arch (q4 i).K)))
                                          (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :);
                                          have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (depth z) 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (depth z + 1) _ (fun i =>
                                          Nat.log 2 (Nat.card (q2 i × Arch (q4 i).K)) + 1) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :);
                                          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (depth z + 1)) _ (fun i => Fin (Nat.log 2 (Nat.card (q2 i × Arch (q4 i).K)) + 1))
                                          (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Bool × Bool × Bool)) _ (fun i => Bool × Bool × Bool) q12
                                          (@Transfer.tr_std q1 Type (Bool × Bool × Bool)) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)
                                          (q4 q15) :); have q17 := (Transfer.finish _ _ (Transfer.tr_nonempty (paddles z) _ q14) q16 :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                          (Type 1) StationField) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :)
                                        exact Transfer.doneClose _ _ q22); intro capture capture); exact ⟨(⟨0,by omega⟩,default)⟩
set_option maxHeartbeats 4000000 in
instance bench_nonempty (n) : Nonempty (Bench.Row n) := by
  (suffices q0 : ∀ (n : ℕ), Nonempty (Fin (n ^ 2 + 1) × Fin (n ^ 2 + 1) × Fin (n ^ 2 + 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 n) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ 2) _ (fun i => q2 i ^ 2)
        (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat (n ^ 2) 1) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ 2 + 1) _ (fun i => q2 i ^ 2 + 1) (@Transfer.Prog.models_empty q1) q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Bench.Axis n) _ (fun i => Fin (q2 i ^ 2 + 1))
        (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (Bench.Axis n) (Bench.Axis n)) _ (fun i => Fin (q2 i ^ 2 + 1) × Fin (q2 i ^ 2 + 1)) q11
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q11 q10)) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ (Transfer.tr_nonempty
        (Bench.Row n) _ q13) (fun (q14 : ShelfModel.Sample) => q0 (q2 q14)) :); (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
      exact Transfer.doneClose _ _ q18); clear n; intro n); exact ⟨(⟨0,by omega⟩,⟨0,by omega⟩,⟨0,by omega⟩)⟩

end Params

namespace Marquee
variable {z : Plates true} {s t : Slot} {x y : ℝˢ} {m : Marquee z} {U : (z.V 1).Sub}
variable (m) (f : z.Ribbon) (k n : ℕˢ)

/-- Hypotheses for test to force synchronization. -/
structure Rig : Prop where
  pos : 0 < k
  dial : m.Dial k
  fit : f.Fit k
  big : 1 ≺ₐ[z.G.v] (n:ℝˢ)

def branchChoice (s : Slot) (tag : Hy (Fin 4)) (j : ℕˢ) :=
  if tag = std 3 ∧ z.Live s then (z.br s (f.gate j)).comp (z.ev s z.ports)
  else z.ev s z.ports

set_option maxRecDepth 100000 in
lemma legal_branchChoice : Legal (branchChoice f) := by unfold branchChoice; (set_option backward.isDefEq.respectTransparency false in
                                                                                       let q6 := internalSpace Dyn
                                                                                       let q29 := z.toSheets
                                                                                       let q30 := q29.toParams
                                                                                       let q48 := q30.toSettings
                                                                                       let q49 := Chassis.C q29.toChassis
                                                                                       let q51 : (Hy ℝ) := hnatCast (Params.ports q30)
                                                                                       let q52 := Sheets.V q29 q51
                                                                                       let q58 := fun (ρ : PUnit.{1}) => StationField
                                                                                       let q59 := fun (ρ : (_ : Sigma q58) × Type) => Gal(ρ.1.2.K/ℚ) → ℕ
                                                                                       let q70 := Space.hom q6 q49.zoneSpace
                                                                                       exact fun (q1 : Probe) => have q72 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) =>
                                                                                         have q69 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Hy (Fin 4)) (q10 : Plot q9) => have q67 := (fun
                                                                                         (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℕ)) (q14 : Plot q13) =>
                                                                                         have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (fixed (Fin 4)) q11 :); have q16 := (Plot.app
                                                                                         (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (Plot.app (legal_internal_eq q11) q15) (Plot.app
                                                                                         (Plot.asLegal q10 q11) q16) :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Fin 4))) (@std (Fin 4) (@OfNat.ofNat (Fin 4)
                                                                                         (nat_lit 3) _)) q11 :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q11 :); have q22 := (fun
                                                                                         (q20 : NSA.Obj.El q11.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 q20)))) :); have q24 := (fun (q23 : NSA.Obj.El q11.obj) => Slot.I._proof_1
                                                                                         (q4 (ieval q8 (ieval q12 q23))) :); have q25 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :); have q26 := (Transfer.Prog.plot_push _
                                                                                         (fun ρ => Stamp) q19 (Plot.app (Plot.asLegal q5 q11) q25) :); have q27 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4
                                                                                         (ieval q8 (ieval q12 i)))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q26) :); have q28 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
                                                                                         Slot.b (q4 (ieval q8 (ieval q12 i)))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q27) :); have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                         (fixed ℝ)) (Params.slotCap q30) q11 :); have q32 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                         ℝ) q28 q31) :); have q35 := (fun (q33 : NSA.Obj.El q11.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12 q33)))) :);
                                                                                         have q38 := (fun (q36 : NSA.Obj.El q11.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 q36)))) :); have q39 := (@Transfer.Prog.plot_push _ _
                                                                                         (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q12 i)))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q27) :);
                                                                                         have q40 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q39) :); have q41 := (Transfer.Prog.plot_readProp _
                                                                                         (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q40 q31) :); have q43 := (fun (q42 : NSA.Obj.El q11.obj) => Slot.t._proof_1 (q4
                                                                                         (ieval q8 (ieval q12 q42))) :); have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q12 i)))) q19
                                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q26) :); have q45 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _
                                                                                         (fun ρ => ℝ) q44 q31) :); have q46 := (Plot.app (Plot.app (legal_and q11) q32) (Plot.app (Plot.app (legal_and q11) q41) q45) :);
                                                                                         have q47 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_and q11) (Plot.app q17 q18)) (fun i => Params.Live q30 (q4 (ieval q8 (ieval q12 i)))) q46 :);
                                                                                         have q50 := (@Hom.legal_comp q48.G (Chassis.sigX q29.toChassis) q49 q11 :); have q53 := (@legal_auto _ _ _ (@Obj.instAllLegal _ _ q49) q52 q11 :);
                                                                                         have q54 := (Plot.app (@Sheets.legal_X true q29 q11) (Plot.app (Plot.asLegal q5 q11) q25) :); have q55 := (Plot.app (@Plates.legal_br true z q11)
                                                                                         (Plot.app (Plot.asLegal q5 q11) q25) :); have q57 := (fun (q56 : NSA.Obj.El q11.obj) => @Params.Ribbon.gate._proof_1 q30 f (q13 q56) :);
                                                                                         have q60 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) (Transfer.Prog.push ((_ : Sigma q58) × Type) q59 (Arr (NF.Gal q30.k) (fixed ℕ))
                                                                                         (Transfer.Prog.push (Sigma q58) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} q58
                                                                                         (fixed StationField) Transfer.Prog.empty q30.k) q48.L) f) q11 :); have q61 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 (Transfer.Prog.plot_push _
                                                                                         (fun ρ => ℕ) q60 q14) :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ q55 (fun i => Params.Ribbon.gate f (q13 i)) q61 :); have q63 := (Plot.app (Plot.app
                                                                                         (Plot.app (Plot.app q50 q53) q54) q54) q62 :); have q64 := (Plot.app (@Plates.legal_ev true z q11) (Plot.app (Plot.asLegal q5 q11) q25) :);
                                                                                         have q65 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q51 q11 :); (plot_ite q47 (Plot.app q63 (Plot.app q64 q65)) (Plot.app q64 q65) :) :);
                                                                                         (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => Hom q52 (Sheets.X q29 (q4 (ieval q8 i)))) q6 q49.zoneSpace (fun i =>
                                                                                         instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => Hom.instLawZoneSpace) (fun (i : NSA.Obj.El q7.obj) => fun (j : NSA.Obj.El (fixed ℕ)) => @ite (Hom q52
                                                                                         (Sheets.X q29 (q4 (ieval q8 i)))) (@And (@Eq (Hy (Fin 4)) (q9 i) (@std (Fin 4) (@OfNat.ofNat (Fin 4) (nat_lit 3) _))) (Params.Live q30 (q4
                                                                                         (ieval q8 i)))) _ (Hom.comp (Plates.br z (q4 (ieval q8 i)) (Params.Ribbon.gate f j)) (Plates.ev z (q4 (ieval q8 i)) q51)) (Plates.ev z (q4
                                                                                         (ieval q8 i)) q51)) q67 :) :); (@plot_fun q2 (fun i => Hy (Fin 4)) (fun i x => NSA.Obj.El (fixed ℕ) → Hom q52 (Sheets.X q29 (q4 i))) q6 q70 (fun i =>
                                                                                         instLawElInternalSpaceDyn (fixed (Fin 4))) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun (tag : Hy (Fin 4)) => fun (j : NSA.Obj.El
                                                                                         (fixed ℕ)) => @ite (Hom q52 (Sheets.X q29 (q4 i))) (@And (@Eq (Hy (Fin 4)) tag (@std (Fin 4) (@OfNat.ofNat (Fin 4) (nat_lit 3) _))) (Params.Live q30
                                                                                         (q4 i))) _ (Hom.comp (Plates.br z (q4 i) (Params.Ribbon.gate f j)) (Plates.ev z (q4 i) q51)) (Plates.ev z (q4 i) q51)) q69 :) :);
                                                                                         (@plot_fun q1 (fun i => Slot) (fun i x => Hy (Fin 4) → NSA.Obj.El (fixed ℕ) → Hom q52 (Sheets.X q29 x)) q6 (Space.hom q6 q70) (fun i =>
                                                                                            instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) => fun (s : Slot) => fun (tag : Hy (Fin 4)) =>
                                                                                            fun (j : NSA.Obj.El (fixed ℕ)) => @ite (Hom q52 (Sheets.X q29 s)) (@And (@Eq (Hy (Fin 4)) tag (@std (Fin 4) (@OfNat.ofNat (Fin 4) (nat_lit 3) _)))
                                                                                            (Params.Live q30 s)) _ (Hom.comp (Plates.br z s (Params.Ribbon.gate f j)) (Plates.ev z s q51)) (Plates.ev z s q51)) q72 :))

/-- Recipe down to a single column: 0 = paddle, 1 = notch, 2 = slot eval (if available), 3 =
slot eval with branch gate (if live). -/
def pick (tag : Hy (Fin 4)) (pad : z.paddles) (j : ℕˢ) (s : Slot) (i : z.Ports) :=
  if tag = std 0 then m.ad pad
  else if tag ≠ std 1 ∧ z.Extra s then z.voice s (branchChoice f s tag j) i
  else z.vx 1 z.ports (z.natMat (z.tinyNotch j))

def select (a : z.Selector k n) :=
  let b := isnd a
  let c := isnd b
  let d := isnd c
  m.pick f (ifst a) (ifst b) (hval (ifst c)) (Bench.chair (ifst d)) (isnd d)

lemma legal_pick : Legal (m.pick f) := by unfold pick; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_ite (Plot.app
                                            (Plot.app (Plot.app (legal_internal_eq J_4) (legal_auto (fixed (Fin 4)) J_4)) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                            (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (legal_auto (std 0) J_4)) (Plot.app (legal_ad m J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                            (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_ite (Plot.app (Plot.app (legal_and J_4) (Plot.app (legal_not J_4)
  (Plot.app (Plot.app (Plot.app (legal_internal_eq J_4) (legal_auto (fixed (Fin 4)) J_4)) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (legal_auto (std 1) J_4)))) (Plot.app (Plot.app (legal_and J_4) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_4) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_4) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (legal_auto (Params.loft z.toParams) J_4)))) (Plot.app
  (Plot.app (legal_and J_4) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J_4) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_4) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_4) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_4) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))))) (legal_auto (z.bar ^ 2) J_4))))
  (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_4)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_4)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_4) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app
    (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (legal_auto (Params.slotCap z.toParams) J_4)))))) (Plot.app (Plot.app (Plot.app (Plates.legal_voice z J_4) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app (Plot.app (legal_branchChoice f J_4) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) a_4) (Plot.app (Plot.app (Plot.app (Plates.legal_vx z J_4) (legal_auto 1 J_4)) (legal_auto (↑(Params.ports z.toParams)) J_4)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J_4) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ρ.1.2.K) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) J_4) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty 2) J_4) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 % ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_4) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty 2) J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4))))))) (legal_auto (logUnit z.n) J_4)))))))) (legal_auto 1 J_4)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma legal_select : Legal (m.select f k n) := by unfold select; (set_option backward.isDefEq.respectTransparency false in
                                                                           let q5 := z.toParams
                                                                           let q6 := Params.Selector q5 k n
                                                                           let q9 := Params.paddles q5
                                                                           let q10 := Params.Ports q5
                                                                           let q11 := ProdObj (Bench.Row n) q10
                                                                           let q12 := ProdObj (HFin k) q11
                                                                           let q13 := ProdObj q9 q12
                                                                           have q15 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                                           let q16 := GermKit.U.standard Type
                                                                           let q18 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2
                                                                           have q31 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                           let q43 := Bench.Axis n
                                                                           let q44 := ProdObj q43 q43
                                                                           let q50 := n ^ 2 + 1
                                                                           let q63 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty q43
                                                                           exact fun (q1 : Probe) => have q124 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q6) (q7 : Plot q4) =>
                                                                             have q14 := (fun (q8 : NSA.Obj.El q2.obj) => @ifst._proof_1 (fixed (Fin 4)) q13 (q4 q8) :); have q17 := (@legal_auto _ _ _ q15 (Transfer.Prog.push
                                                                             ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty (fixed (Fin 4))) q13) q2 :);
                                                                             have q19 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 (Transfer.Prog.plot_push _ q18 q17 q7) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_pick z m f q2)
                                                                             (fun i => ifst (q4 i)) q19 :); have q22 := (fun (q21 : NSA.Obj.El q2.obj) => @ifst._proof_1 q9 q12 (isnd (q4 q21)) :); have q23 := (@legal_auto _ _ _ q15
                                                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty q9) q12) q2 :);
                                                                             have q25 := (fun (q24 : NSA.Obj.El q2.obj) => @isnd._proof_1 (fixed (Fin 4)) q13 (q4 q24) :); have q26 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q25
                                                                             (Transfer.Prog.plot_push _ q18 q17 q7) :); have q27 := (@Transfer.Prog.plot_push _ _ q18 _ _ (fun i => isnd (q4 i)) q23 q26 :);
                                                                             have q28 := (@Plot.app _ _ _ _ _ _ _ _ q20 (fun i => ifst (isnd (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q27) :); have q30 := (fun
                                                                             (q29 : NSA.Obj.El q2.obj) => @hval._proof_1 k (ifst (isnd (isnd (q4 q29)))) :); have q32 := (@legal_auto _ _ _ q31 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                             (fixed ℕ) Transfer.Prog.empty k) q2 :); have q35 := (fun (q33 : NSA.Obj.El q2.obj) => @ifst._proof_1 (HFin k) q11 (isnd (isnd (q4 q33))) :);
                                                                             have q36 := (@legal_auto _ _ _ q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                             Type) q16 Transfer.Prog.empty (HFin k)) q11) q2 :); have q38 := (fun (q37 : NSA.Obj.El q2.obj) => @isnd._proof_1 q9 q12 (isnd (q4 q37)) :);
                                                                             have q39 := (@Transfer.Prog.plot_push _ _ q18 _ _ (fun i => isnd (isnd (q4 i))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q27) :);
                                                                             have q40 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _ (fun i => ifst (isnd (isnd (q4 i)))) q32 (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q39) :);
                                                                             have q41 := (@Plot.app _ _ _ _ _ _ _ _ q28 (fun i => hval (ifst (isnd (isnd (q4 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q40) :);
                                                                             have q47 : (∀ (q42 : NSA.Obj.El q2.obj), Transfer.Prog.Fits ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ => Stamp) (fun ρ =>
                                                                               if h : 0 < ρ.1.1.2 ∧ ρ.1.1.2 < ρ.1.2 ∧ ρ.1.2 ≤ 2 * ρ.1.1.2 ∧ 0 < ρ.2 then { a := ρ.1.1.2, b := ρ.1.2, pos := Bench.shape._proof_2 ρ h, lt := Bench.shape._proof_3 ρ h, t := ρ.2, t_pos := Bench.shape._proof_4 ρ h, b_le := Bench.shape._proof_5 ρ h } else default)
                                                                               (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ)
                                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (Bench.step (ifst (ifst (isnd (isnd (isnd (q4 q42)))))))) (Bench.step (ifst (isnd (ifst
                                                                               (isnd (isnd (isnd (q4 q42))))))))) (Bench.step (isnd (isnd (ifst (isnd (isnd (isnd (q4 q42))))))))) (fixed Stamp)) := (fun (q42 : NSA.Obj.El q2.obj) =>
                                                                             let q45 := (ifst (isnd (isnd (isnd (q4 q42)))) :); (Bench.shape._proof_6 (Bench.step (ifst q45)) (Bench.step (ifst (isnd q45))) (Bench.step (isnd
                                                                             (isnd q45))) :) :); have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q2 :); have q52 := (fun
                                                                             (q49 : NSA.Obj.El q2.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (hval (ifst (ifst (isnd (isnd (isnd (q4 q49)))))))) (hnatCast n) :);
                                                                             have q55 := (fun (q53 : NSA.Obj.El q2.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (hval (ifst (ifst (isnd (isnd (isnd (q4 q53))))))) :); have q58 := (fun
                                                                             (q56 : NSA.Obj.El q2.obj) => @hval._proof_1 q50 (ifst (ifst (isnd (isnd (isnd (q4 q56)))))) :); have q59 := (@legal_auto _ _ _ q31
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q50) q2 :); have q62 := (fun (q60 : NSA.Obj.El q2.obj) => @ifst._proof_1 q43 q44 (ifst
                                                                             (isnd (isnd (isnd (q4 q60))))) :); have q64 := (@legal_auto _ _ _ q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 q63 q44) q2 :);
                                                                             have q67 := (fun (q65 : NSA.Obj.El q2.obj) => @ifst._proof_1 (Bench.Row n) q10 (isnd (isnd (isnd (q4 q65)))) :); have q68 := (@legal_auto _ _ _ q15
                                                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty (Bench.Row n)) q10) q2 :);
                                                                             have q71 := (fun (q69 : NSA.Obj.El q2.obj) => @isnd._proof_1 (HFin k) q11 (isnd (isnd (q4 q69))) :); have q72 := (@Transfer.Prog.plot_push _ _ q18 _ _ (fun i =>
                                                                             isnd (isnd (isnd (q4 i)))) q68 (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q39) :); have q73 := (@Transfer.Prog.plot_push _ _ q18 _ _ (fun i => ifst (isnd (isnd
                                                                             (isnd (q4 i))))) q64 (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q72) :); have q74 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _ (fun i => ifst (ifst (isnd
                                                                             (isnd (isnd (q4 i)))))) q59 (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 q73) :); have q75 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (ifst
                                                                             (ifst (isnd (isnd (isnd (q4 i))))))) q48 (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q74) :); have q76 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
                                                                             hnatCast (hval (ifst (ifst (isnd (isnd (isnd (q4 i)))))))) q48 (@Transfer.Prog.plot_read _ _ _ _ _ _ q55 q75) :); have q77 := (@legal_auto _ _ _
                                                                             (NSA.instAllLegalEl (fixed ℝ)) (hnatCast n) q2 :); have q78 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q52 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q76 q77) :);
                                                                             have q79 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Bench.step (ifst (ifst (isnd (isnd (isnd (q4 i))))))) q48 q78 :); have q82 := (fun
                                                                             (q80 : NSA.Obj.El q2.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (hval (ifst (isnd (ifst (isnd (isnd (isnd (q4 q80)))))))))
                                                                             (hnatCast n) :); have q85 := (fun (q83 : NSA.Obj.El q2.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (hval (ifst (isnd (ifst (isnd (isnd (isnd (q4 q83)))))))) :);
                                                                             have q88 := (fun (q86 : NSA.Obj.El q2.obj) => @hval._proof_1 q50 (ifst (isnd (ifst (isnd (isnd (isnd (q4 q86))))))) :); have q91 := (fun
                                                                             (q89 : NSA.Obj.El q2.obj) => @ifst._proof_1 q43 q43 (isnd (ifst (isnd (isnd (isnd (q4 q89)))))) :); have q92 := (@legal_auto _ _ _ q15 (Transfer.Prog.push
                                                                             ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 q63 q43) q2 :); have q95 := (fun (q93 : NSA.Obj.El q2.obj) => @isnd._proof_1 q43 q44 (ifst (isnd (isnd (isnd
                                                                             (q4 q93))))) :); have q96 := (@Transfer.Prog.plot_push _ _ q18 _ _ (fun i => isnd (ifst (isnd (isnd (isnd (q4 i)))))) q92
                                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q95 q73) :); have q97 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _ (fun i => ifst (isnd (ifst (isnd (isnd (isnd
                                                                             (q4 i))))))) q59 (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 q96) :); have q98 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (ifst (isnd (ifst
                                                                             (isnd (isnd (isnd (q4 i)))))))) q48 (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q97) :); have q99 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i =>
                                                                             hnatCast (hval (ifst (isnd (ifst (isnd (isnd (isnd (q4 i))))))))) q48 (@Transfer.Prog.plot_read _ _ _ _ _ _ q85 q98) :);
                                                                             have q100 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q82 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q99 q77) :); have q101 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                             ℝ) _ _ (fun i => Bench.step (ifst (isnd (ifst (isnd (isnd (isnd (q4 i)))))))) q79 q100 :); have q104 := (fun (q102 : NSA.Obj.El q2.obj) =>
                                                                             @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (hval (isnd (isnd (ifst (isnd (isnd (isnd (q4 q102))))))))) (hnatCast n) :); have q107 := (fun
                                                                             (q105 : NSA.Obj.El q2.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (hval (isnd (isnd (ifst (isnd (isnd (isnd (q4 q105)))))))) :); have q110 := (fun
                                                                             (q108 : NSA.Obj.El q2.obj) => @hval._proof_1 q50 (isnd (isnd (ifst (isnd (isnd (isnd (q4 q108))))))) :); have q113 := (fun (q111 : NSA.Obj.El q2.obj) =>
                                                                             @isnd._proof_1 q43 q43 (isnd (ifst (isnd (isnd (isnd (q4 q111)))))) :); have q114 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _ (fun i => isnd (isnd
                                                                             (ifst (isnd (isnd (isnd (q4 i))))))) q59 (@Transfer.Prog.plot_read _ _ _ _ _ _ q113 q96) :); have q115 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i =>
                                                                             hval (isnd (isnd (ifst (isnd (isnd (isnd (q4 i)))))))) q48 (@Transfer.Prog.plot_read _ _ _ _ _ _ q110 q114) :); have q116 := (@Transfer.Prog.plot_push _ _
                                                                             (fun ρ => ℝ) _ _ (fun i => hnatCast (hval (isnd (isnd (ifst (isnd (isnd (isnd (q4 i))))))))) q48 (@Transfer.Prog.plot_read _ _ _ _ _ _ q107 q115) :);
                                                                             have q117 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q104 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q116 q77) :); have q118 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                             ℝ) _ _ (fun i => Bench.step (isnd (isnd (ifst (isnd (isnd (isnd (q4 i)))))))) q101 q117 :); have q119 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun i => Bench.chair (ifst
                                                                             (isnd (isnd (isnd (q4 i)))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q118) :); have q122 := (fun (q120 : NSA.Obj.El q2.obj) => @isnd._proof_1 (Bench.Row n) q10
                                                                             (isnd (isnd (isnd (q4 q120)))) :); (@Plot.app _ _ _ _ _ _ _ _ q119 (fun i => isnd (isnd (isnd (isnd (q4 i)))))
                                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q122 q72) :) :); (@plot_fun q1 (fun i => NSA.Obj.El q6) (fun i x => Hom (Sheets.V z.toSheets 1) (Sheets.V z.toSheets
                                                                                                                                       (hnatCast (Params.ports q5)))) (internalSpace Dyn) ((Chassis.C z.toChassis).zoneSpace) (fun i =>
                                                                                                                                       instLawElInternalSpaceDyn q6) (fun i x => Hom.instLawZoneSpace) (fun i a => have b := isnd a;
                                                                                                                                       have c := isnd b; have d := isnd c; pick m f (ifst a) (ifst b) (hval (ifst c)) (Bench.chair (ifst d))
                                                                                                                                       (isnd d)) q124 :))

variable [Pages z]

/-- Menu of guards (unit endomorphisms). -/
def alarm (a : z.Guards k n) := m.peel (m.select f k n (ifst a)) (isnd a)

lemma legal_alarm : Legal (m.alarm f k n) := by unfold alarm; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_peel m J) (Plot.app (legal_select m f k n J) (Transfer.Prog.plot_read
                                                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                  (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
                                                  (Params.Selector z.toParams k n)) (Params.Ports z.toParams)) J) a)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (Params.Selector z.toParams k n)) (Params.Ports z.toParams)) J) a))

/-- Good unit cut. -/
structure Attuned (m : Marquee z) (U : (z.V 1).Sub) : Prop where
  full : m.Full U
  level : z.height U.zone = 0
  hear : ∀ s, z.Extra s → m.Tuned U s

variable {m f k n}
variable [PlusPage z]

set_option maxHeartbeats 4000000 in
/-- Guard theorem: the tests suffice. -/
lemma play (rig : m.Rig f k n) (level : z.height U.zone = 0)
    (preserve : ∀ a, (m.alarm f k n a).image U ≤ U) : m.Attuned U := by
  have cue (tag pad) (j : HFin k) (r : Bench.Row n) (i) :
      m.Cue U (m.pick f tag pad (hval j) (Bench.chair r) i) := by
    intro out
    simpa only [alarm,select,ifst_ipair,isnd_ipair] using preserve
      (ipair (ipair tag (ipair pad (ipair j (ipair r i)))) out)
  obtain ⟨j₀⟩ : Nonempty (HFin k) := by
    have p := rig.pos; (suffices q0 : ∀ {k : ℕ}, 0 < k → Nonempty (Fin k) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q14 := (fun
                             (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
                             have q13 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q7.run i))
                             (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ (Transfer.tr_nonempty (HFin k) _ q10) (fun
                             (q11 : ShelfModel.Sample) => q0 (q8 q11)) :); (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
                           exact Transfer.doneClose _ _ q16); clear k play rig preserve cue p; intro k p); exact ⟨⟨0,p⟩⟩
  let p : z.paddles := Classical.ofNonempty
  let r₀ : Bench.Row n := Classical.ofNonempty
  let i₀ : z.Ports := Classical.ofNonempty
  have inj {i j : Fin 4} (h : i ≠ j) : std i ≠ std j := by
    exact (std_injective (α := Fin 4)).ne h
  have h : m.Full U := by
    apply m.full U rig.dial
    · intro j
      have c := cue (std 1) p j r₀ i₀
      rwa [pick,if_neg (inj (by decide)),if_neg (fun h => h.1 rfl)] at c
    · intro pad
      have c := cue (std 0) pad j₀ r₀ i₀
      rwa [pick,if_pos rfl] at c
  refine ⟨h,level,fun _ hs => tune h hs rig.big ?_⟩
  intro r hr

  have listenR : m.Hear U (Bench.chair r) := by
    apply listen hr
    intro i
    have c := cue (std 2) p j₀ r i
    rwa [pick,if_neg (inj (by decide)),if_pos ⟨inj (by decide),hr⟩,branchChoice,
      if_neg (fun h => inj (by decide) h.1)] at c
  refine ⟨listenR,?_⟩
  intro l A cheap
  refine stable_br rig.dial.test rig.fit l h listenR ?_ cheap
  intro j hj
  obtain ⟨i,rfl⟩ : ∃ i : HFin k, hval i = j := by (suffices q0 : ∀ (j : ℕ) {k : ℕ}, j < k → ∃ (i : Fin k), i.val = j from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                                                        (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                        (fixed ℕ) _ k _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q25 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2
                                                        (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                                        (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q21 := (fun (q13 : NSA.Obj.El (HFin k)) (q14 : Reidx q9.stage)
                                                        (q15 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q14.run i)))) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4
                                                        (q9.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q5 q9) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                                        (HFin k) _ q13 _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k q13) _ q18 :); (Transfer.tr_eq _ _ (hval q13) _ _ _ q19 (Rep.reidx
                                                        (Rep.reidx q3 q9) q14) :) :); have q22 := (Transfer.tr_ex (HFin k) _ (fun i => hval i = j) (fun i i_1 => i_1.val = q2 (q9.run i)) q12 q21 :); have q24 := (Transfer.finish _ _ q22 (fun
                                                        (q23 : ShelfModel.Sample) => q0 _ (q10 q23)) :); (Transfer.doneBase q9.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ hj _ q8 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                        (@Transfer.tr_std q1 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
                                                      exact Transfer.doneClose _ _ q30); clear k play rig preserve cue j₀ j hj; intro j k hj); exact ⟨⟨j,hj⟩,rfl⟩
  apply listen_br h l
  intro out
  have c := cue (std 3) p i r out
  rwa [pick,if_neg (inj (by decide)),if_pos ⟨inj (by decide),hr⟩,branchChoice,
    if_pos ⟨rfl,l⟩] at c

omit [PlusPage z] in
lemma spread_mass : z.mass (m.spread U).zone = U.dim :=
  congrArg Sub.dim (m.reach_one U)

omit [Pages z] [PlusPage z] in
lemma Full.strut (h : m.Full U) (A) :
    (m.spread U).zone.image (m.grid.strut A) ≤ (m.spread U).zone := by
  rw [← m.hub.zone_byMap_image m.hub]
  exact Sub.zone_le.mpr (h A)

/-- Synchronization. -/
lemma Attuned.radix (a : m.Attuned U) : RadixSync m.grid m.W (m.spread U).zone where
  ht := m.height_spread U a.level
  track A := by rw [← m.table]; exact a.full.strut _
  dim_restrict wx := by rw [spread_mass,mul_comm]; exact a.full.length wx
  ev hs := (a.hear _ hs.offstage).1.ev a.full hs
  ev_extra hs x0 x1 := by
    have w := m.stage
    apply (a.hear _ hs).1.low a.full hs <;> (first
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                let q2 := z.toParams
                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                let q6 := Scale.v (Params.d q2)
                                                let q7 := Tropic.Step.one q5
                                                let q9 := Tropic.Step.two q5
                                                let q10 := q2.toSettings
                                                let q11 := Scale.v q10.G
                                                have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q11 q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                have q13 := Tropic.Step.cmp_link q5 (Scale.v q10.sharp) q11 q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                let q15 : (Hy ℝ) := hnatCast (Params.ports q2)
                                                have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q17 := Params.loft q2 ^ 2
                                                let q18 := Tropic.Op.sub q5 (q17 + 2) q15
                                                let q19 := Tropic.Op.sub q5 qi1 q17
                                                let q20 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => qi1) (Tropic.fork q5 2 (fun h => q15) fun h => 2))
                                                                                   (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q17) fun h => q17 + 2) (Tropic.fork q5 6 (fun h => q18) fun h => q19)) }
                                                have q21 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q20 3 2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 0 q7 19 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
                                                have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q20 q17 _ (@Tropic.spot_intro q5 q20 4 q17 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 3 2 19 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q20 5 _ 19 rfl rfl) rfl)
                                                have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22) _ (@Tropic.Lin.rzPlus q5 q20 _ (@Tropic.Lin.radd q5 q20 q18 _ (@Tropic.spot_intro q5 q20 6 q18 19 rfl rfl) q15 _
                                                  (@Tropic.spot_intro q5 q20 2 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 5 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q15)) _ (@Tropic.Lin.radd q5 q20 q19 _
                                                  (@Tropic.spot_intro q5 q20 7 q19 19 rfl rfl) q17 _ (@Tropic.spot_intro q5 q20 4 q17 19 rfl rfl) qi1 _ (@Tropic.spot_intro q5 q20 1 qi1 19 rfl rfl) (@Tropic.Op.subRow q5 qi1 q17)))
                                                have q26 := fun (q24 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q24)
                                                have q27 := Tropic.Lin.ofGood _ _ _ qi1 _ _ _ (Tropic.spot_intro q5 q20 0 q7 19 rfl rfl) (byContradiction q26)
                                                have q28 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q27 2
                                                have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qi1 _ q23) _ q28
                                                have q31 := @Iff.mp _ (Tropic.Good q5 true true q18) (@Tropic.Op.leSub q5 _ q15) (@And.left _ _ (@Params.ports_bounds q2))
                                                have q32 := Tropic.Lin.ofGood _ _ _ qi1 _ _ _ (Tropic.spot_intro q5 q20 6 q18 19 rfl rfl) q31
                                                have q33 := @Iff.mp _ (Tropic.Good q5 true true q19) (Tropic.Op.leSub q5 qi1 q17) x1
                                                have q34 := Tropic.Lin.ofGood _ _ _ qi1 _ _ _ (Tropic.spot_intro q5 q20 7 q19 19 rfl rfl) q33
                                                have q35 := Tropic.Lin.plus q5 q20 true qi1 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q34
                                                have q46 := fun (q1 : ¬Params.Width q2 qi1) => have q8 := (fun (q3 : Tropic.Cmp q5 q6 qi1 q7) => q1 (@And.intro _ _ x0 q3) :); have q39 := (fun (q37 : Tropic.Good q5 true true qi1) =>
                                                  Tropic.Step.cmp_z _ _ _ _ q8 (Tropic.Step.sign_zero q5 qi1 x0 q37) :); have q41 := (fun (q14 : ¬Tropic.Cmp q5 q9 qi1 q15) => have q30 := (Tropic.Lin.ofSmall q5 q20 true qi1 true q15
                                                  (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q5 q20 2 q15 19 rfl rfl) q14 :); have q36 := (Tropic.Lin.plus q5 q20 true qi1 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q30
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) q35 :); (Tropic.Lin.finish q5 q20 true qi1 true (Tropic.Pack.spot
                                                  (Nat.pow 19 1)) (@Tropic.spot_intro q5 _ 1 qi1 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                                  (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                  (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot
                                                  (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q36) 0
                                                  (@Tropic.checked q5 q20 _ 19 rfl rfl) q39 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q5 q20 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 0 q7 19 rfl rfl) (And.right w) q42 (Tropic.Mag.rootMark q5 q6) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q5 q20 1 qi1 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 2 q15 19 rfl rfl) (byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q6) :);
                                                  have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 qi1 19 rfl rfl) q8 q13 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44)
                                                  (@Tropic.checked q5 q20 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :)
                                                exact byContradiction q46)
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                let q2 : (Hy ℝ) := hnatCast (Params.ports z.toParams)
                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                let q5 := Tropic.Op.sub q4 qi1 q2
                                                have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q7 := Tropic.Step.one q4
                                                let q8 := Params.loft z.toParams ^ 2
                                                let q9 := Tropic.Op.sub q4 (q8 + 2) q2
                                                let q10 := Tropic.Op.sub q4 qi1 q8
                                                let q11 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => qi1) fun h => 2))
                                                                                   (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q7) fun h => q8) (Tropic.fork q4 6 (fun h => q8 + 2) (Tropic.fork q4 7 (fun h => q9) fun h => q10))) }
                                                have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q2 21 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 qi1 21 rfl rfl)
                                                  (Tropic.Op.subRow q4 qi1 q2)
                                                have q13 := Tropic.Lin.rscale q4 q11 2 (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q4 q11 3 2 21 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 21 4))
                                                  (Tropic.spot_intro q4 q11 4 q7 21 rfl rfl) 1 2 (Tropic.Op.castRow q4 2)
                                                have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                                                have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q8 _ (@Tropic.spot_intro q4 q11 5 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 2 21 rfl rfl) _ _
                                                  (@Tropic.spot_intro q4 q11 6 _ 21 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.radd q4 q11 q9 _ (@Tropic.spot_intro q4 q11 7 q9 21 rfl rfl) q2 _
                                                  (Tropic.spot_intro q4 q11 1 q2 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 6 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ q2)) _ (@Tropic.Lin.radd q4 q11 q10 _
                                                  (@Tropic.spot_intro q4 q11 8 q10 21 rfl rfl) q8 _ (@Tropic.spot_intro q4 q11 5 q8 21 rfl rfl) qi1 _ (Tropic.spot_intro q4 q11 2 qi1 21 rfl rfl) (@Tropic.Op.subRow q4 qi1 q8)))
                                                have q16 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                                have q22 := @Iff.mp _ (Tropic.Good q4 true true q9) (@Tropic.Op.leSub q4 _ q2) (@And.left _ _ (@Params.ports_bounds _))
                                                have q23 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q11 7 q9 21 rfl rfl) q22
                                                have q24 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 qi1 q8) x1
                                                have q25 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q11 8 q10 21 rfl rfl) q24
                                                have q26 := Tropic.Lin.plus q4 q11 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q25
                                                have q28 := fun (q1 : ¬qi1 ≤ q2) => have q19 := (fun (q17 : ¬Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 qi1 q2) (@Tropic.Step.sign_cover q4 q5 q17)) :);
                                                  have q20 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q11 0 q5 21 rfl rfl) (byContradiction q19) :); have q21 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.spot
                                                  (Nat.pow 21 0)) q20 :); (Tropic.Lin.finish q4 q11 true q7 true (Tropic.Pack.spot (Nat.pow 21 4)) (@Tropic.spot_intro _ _ 4 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                             (Tropic.Pack.spot (Nat.pow 21 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot
                                                                             (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
                                                                             (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
                                                                             (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))))) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q26) 1
                                                                             (@Tropic.checked q4 q11 _ 21 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                exact byContradiction q28))
  br hs := (a.hear _ hs.offstage).2 hs _
  dim := by rw [← Sub.dim_zone,dim_spread,spread_mass]
  strut := a.full.strut

end Marquee
end OAI.NumberTheory.RankCircuits.Square
