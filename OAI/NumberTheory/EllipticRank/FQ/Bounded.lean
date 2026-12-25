-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Good
public import OAI.NumberTheory.EllipticRank.FQ.Voice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096

open Flow

def Capped (f : Oracle.Reader) := ∃ b, ∀ w, |f w| ≤ b

theorem Capped.zero : Capped fun _ => 0 := ⟨0, by simp⟩

theorem Capped.const_mul {f} (h : Capped f) (a : ℝ) : Capped fun w => a * f w :=
  let ⟨_,h⟩ := h
  ⟨_, fun w => (abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (h w) (abs_nonneg a))⟩

theorem Capped.sum {ι : Type*} {f : ι → Oracle.Reader} (h : ∀ i, Capped (f i))
    (s : Finset ι) : Capped fun w => ∑ i ∈ s, f i w := by
  choose b h using h
  exact ⟨_, fun w => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i w)⟩

namespace Reader

variable {P : Inv.Palette} {E : P.Extra} {b : Book P.K} (r : Reader P E b)

private theorem clamp_bound {ports : Ports}
    (B : Block P.C.tokens.Sym ports) : ∃ d, 0 ≤ d ∧ B.Clamp d := by
  classical
  obtain ⟨s,u⟩ := (Set.finite_range (fun i => |B.s i|)).bddAbove
  obtain ⟨t,v⟩ := ((Finset.finite_toSet B.t.reads.toFinset).image Read.depth).bddAbove
  exact ⟨max (max s t) 0, le_max_right _ _,
    fun i => (u ⟨i,rfl⟩).trans (le_max_of_le_left (le_max_left _ _)),
    fun x h => (v ⟨x,Multiset.mem_toFinset.mpr h,rfl⟩).trans (by simp)⟩

theorem quote_capped (q) : Capped (r.quote q) := by
  let B := Block.mk q.c q.s q.t
  obtain ⟨d,hd,c⟩ := clamp_bound (P := P) B
  exact ⟨_,fun w => (r.blanket w).bound q.v B hd c⟩

theorem fresh_capped (q) : Capped (r.fresh q) := r.quote_capped _

theorem spend_capped (t) : Capped (r.spend t) :=
  ⟨_,fun w => by rw [spend,abs_of_nonneg ((r.cap w).nn t)]; exact (r.cap w).le t⟩

end Reader

namespace Frame
variable (F : Frame) {a b : Shape F.g}

theorem feeMap_capped (x) (f : a.Hom b) : Capped (F.feeMap x f) :=
  F.reader.fresh_capped _

theorem meter_capped (p x) {r : Voice a} (t : F.Cmd r) : Capped (F.meter p x t) :=
  Capped.sum (fun _ => (F.reader.fresh_capped _).const_mul _) _

theorem joint_capped (x) (r : Voice a) : Capped (F.joint x r) :=
  F.reader.fresh_capped _

end Frame

namespace Input

variable (z : Input) {a b : z.Reg}

theorem feeMap_bounded (x : z.Ore a) (f : z.Map a b) : Oracle.Bounded (z.feeMap x f) := by
  (suffices q0 : ∀ (F : Frame), ∀ (capture : Shape F.g), ∀ (x8 : Shape F.g), ∀ (x9 : Bundle F.C capture), ∀ (x10 : Shape.Hom capture x8), @Exists ℝ (fun (x11 : ℝ) => ∀ (w : Oracle.World), @LE.le ℝ _
     (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Frame.feeMap F x9 x10 w)) x11) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q75 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q73 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i)))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q72 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Shape
        (q2 (q4.run (q6.run (q11.run i)))).g) (q13 : Rep q11.stage b.val q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run i))))
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q7 (q11.run i)) q14
        (@Rep.reidx _ _ _ a.val q7 q8 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q15 :); have q71 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q6.run (q11.run
        (q17.run i))))).C (q7 (q11.run (q17.run i)))) (q19 : Rep q17.stage x q18) => have q20 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run (q17.run i))))) (@Transfer.Prog.models_empty q17.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q7 (q11.run
        (q17.run i))) q21 (Rep.reidx (@Rep.reidx _ _ _ a.val q7 q8 q11) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ b.val _ (fun i => q12 (q17.run i)) q22 (Rep.reidx q13 q17) :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q23 :); have q70 := (fun (q25 : Reidx q17.stage) (q26 : (i : ShelfModel.Sample) → Shape.Hom (q7 (q11.run (q17.run (q25.run i)))) (q12 (q17.run
        (q25.run i)))) (q27 : Rep q25.stage f q26) => have q64 := (fun (q28 : Obj.El (fixed ℝ)) (q29 : Reidx q25.stage) (q30 : ShelfModel.Sample → ℝ) (q31 : Rep q29.stage q28 q30) =>
        have q62 : (∀ (q32 : Obj.El Oracle.Worlds) (q33 : Reidx q29.stage) (q34 : ShelfModel.Sample → Oracle.World), Rep q33.stage (α := fun (i : ShelfModel.Sample) => Oracle.World) q32 q34 → Transfer.Tr q33.stage (Transfer.Prog.readProp
          ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) (fixed ℝ) Transfer.Prog.empty |ieval (feeMap z x f) q32|) q28)) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) =>
          ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Frame.feeMap (q2 (q4.run (q6.run (q11.run (q17.run (q25.run (q29.run (q33.run i))))))))
          (q18 (q25.run (q29.run (q33.run i)))) (q26 (q29.run (q33.run i))) (q34 i)|) (q30 (q33.run i)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) =>
          ℝ) () |Frame.feeMap (q2 (q4.run (q6.run (q11.run (q17.run (q25.run (q29.run (q33.run i)))))))) (q18 (q25.run (q29.run (q33.run i)))) (q26 (q29.run (q33.run i))) (q34 i)|) (q30 (q33.run i))) : ℝ)) := (fun
        (q32 : Obj.El Oracle.Worlds) (q33 : Reidx q29.stage) (q34 : ShelfModel.Sample → Oracle.World) (q35 : Rep q33.stage q32 q34) => let q36 := (ieval (feeMap z x f) q32 :);
        have q37 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q36 :); have q45 := (fun (q38 : ShelfModel.Stage) => have q43 := (fun (q39 : ShelfModel.Sample → ℝ) (q40 : Rep q38 q36 q39) => have q41 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q36 _ q39 (@Transfer.Prog.models_empty q38) q40 :); have q42 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q41 (@Transfer.tr_std q38 Type ℝ) :); (Transfer.doneBase q38 _ q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℝ) q43 :) :); have q46 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (feeMap z x f) q32 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q2 (q4.run (q6.run (q11.run (q17.run (q25.run (q29.run (q33.run i)))))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q20 q25) q29) q33) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q7 (q11.run (q17.run (q25.run (q29.run (q33.run i)))))) q47 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _
        (Rep.reidx (@Rep.reidx _ _ _ a.val q7 q8 q11) q17) q25) q29) q33) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ b.val _ (fun i => q12 (q17.run (q25.run (q29.run (q33.run i))))) q48
        (@Rep.reidx _ _ _ b.val _ (@Rep.reidx _ _ _ b.val _ (@Rep.reidx _ _ _ b.val _ (Rep.reidx q13 q17) q25) q29) q33) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Ore z a) _ x _ (fun i => q18 (q25.run
        (q29.run (q33.run i)))) q49 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q18 q19 q25) q29) q33) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Map z a b) _ f _ (fun i => q26
        (q29.run (q33.run i))) q50 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q26 q27 q29) q33) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@feeMap._proof_1 z a b x f) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage Type Oracle.World) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q53 (@Transfer.tr_std q33.stage Type ℝ) :); have q55 := (@Transfer.Prog.models_push q33.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds
        (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (feeMap z x f)
        (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => Frame.feeMap (q2 (q4.run (q6.run (q11.run (q17.run (q25.run (q29.run (q33.run i)))))))) (q18 (q25.run (q29.run (q33.run i)))) (q26 (q29.run (q33.run i)))) q54 q52 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q32 _ q34 q55 q35 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q36 _ (fun i => Frame.feeMap (q2 (q4.run (q6.run (q11.run (q17.run
        (q25.run (q29.run (q33.run i)))))))) (q18 (q25.run (q29.run (q33.run i)))) (q26 (q29.run (q33.run i))) (q34 i)) (@Transfer.Prog.models_empty q33.stage) (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q56) :);
        have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|q36|) _ (fun i => |Frame.feeMap (q2 (q4.run (q6.run (q11.run (q17.run (q25.run
        (q29.run (q33.run i)))))))) (q18 (q25.run (q29.run (q33.run i)))) (q26 (q29.run (q33.run i))) (q34 i)|) (@Transfer.Prog.models_empty q33.stage) (Transfer.rep_rewrite _ _ _ q37 _ _ q58) :); have q60 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q28 _ (fun i => q30 (q33.run i)) q59 (Rep.reidx q31 q33) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q60 :) :); (@Transfer.tr_all q29.stage Oracle.Worlds (fun i => Oracle.World) (fun w =>
        |ieval (feeMap z x f) w| ≤ q28) (fun i w => |Frame.feeMap (q2 (q4.run (q6.run (q11.run (q17.run (q25.run (q29.run i))))))) (q18 (q25.run (q29.run i))) (q26 (q29.run i)) w| ≤ q30 i)
        (@Transfer.tr_std q29.stage Type Oracle.World) q62 :) :); have q65 := (Transfer.tr_ex _ _ (fun b_1 => ∀ (w : Obj.El Oracle.Worlds), |ieval (feeMap z x f) w| ≤ b_1) (fun i b => ∀ (w : Oracle.World), |Frame.feeMap (q2 (q4.run (q6.run
        (q11.run (q17.run (q25.run i)))))) (q18 (q25.run i)) (q26 i) w| ≤ b) (@Transfer.tr_std q25.stage Type ℝ) q64 :); have q68 := (fun (q66 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run (q11.run (q17.run (q25.run q66)))))) (q7 (q11.run
        (q17.run (q25.run q66)))) (q12 (q17.run (q25.run q66))) (q18 (q25.run q66)) (q26 q66) :); have q69 := (Transfer.finish (Oracle.Bounded (feeMap z x f)) _ q65 q68 :); (Transfer.doneBase q25.stage _ q69 :) :); (Transfer.discharge _ _
        (Map z a b) _ _ q24 q70 :) :); (Transfer.discharge _ _ (Ore z a) _ _ q16 q71 :) :); (Transfer.discharge _ _ (shapes z) _ _ q10 q72 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q73 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q75 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q77 :)
      exact Transfer.doneClose _ _ q79); clear x f; intro F capture capture x f); exact F.feeMap_capped x f

theorem meter_bounded (p : z.P) (x : z.Ore a) {r} (t : z.Cmd r) :
    Oracle.Bounded (z.meter p x t) := by
  (suffices q0 : ∀ (F : Frame), ∀ (capture : Shape F.g), ∀ (x9 : F.Label), ∀ (x10 : Bundle F.C capture), ∀ {x11 : Voice capture}, ∀ (x12 : Frame.Cmd F x11), @Exists ℝ (fun (b : ℝ) => ∀ (w : Oracle.World), @LE.le ℝ _
     (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Frame.meter F x9 x10 x12 w)) b) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q43 := meter z p x t
      have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q89 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q87 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i)))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q9 :); have q86 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → (q2
        (q4.run (q6.run (q11.run i)))).Label) (q13 : Rep q11.stage p q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q7 (q11.run i)) q14 (@Rep.reidx _ _ _ a.val q7 q8 q11) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q15 :); have q85 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q6.run (q11.run (q17.run i))))).C (q7 (q11.run
        (q17.run i)))) (q19 : Rep q17.stage x q18) => have q20 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run (q11.run (q17.run i))))) (@Transfer.Prog.models_empty q17.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q7 (q11.run (q17.run i))) q21 (Rep.reidx
        (@Rep.reidx _ _ _ a.val q7 q8 q11) q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q22 :); have q84 := (fun (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → Voice (q7 (q11.run (q17.run
        (q24.run i))))) (q26 : Rep q24.stage r q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run (q17.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage)
        (@Rep.reidx _ _ _ z.f _ q20 q24) :); have q28 := (Rep.reidx (Rep.reidx (@Rep.reidx _ _ _ a.val q7 q8 q11) q17) q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q7 (q11.run
        (q17.run (q24.run i)))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ q25 q29 q26 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q30 :);
        have q83 := (fun (q32 : Reidx q24.stage) (q33 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q6.run (q11.run (q17.run (q24.run (q32.run i))))))) (q25 (q32.run i))) (q34 : Rep q32.stage t q33) => have q76 := (fun (q35 : Obj.El
        (fixed ℝ)) (q36 : Reidx q32.stage) (q37 : ShelfModel.Sample → ℝ) (q38 : Rep q36.stage q35 q37) => have q57 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q12 q13 q17) q24) q32) q36 :);
        have q74 : (∀ (q39 : Obj.El Oracle.Worlds) (q40 : Reidx q36.stage) (q41 : ShelfModel.Sample → Oracle.World), Rep q40.stage (α := fun (i : ShelfModel.Sample) => Oracle.World) q39 q41 → Transfer.Tr q40.stage (Transfer.Prog.readProp
          ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) (fixed ℝ) Transfer.Prog.empty |ieval q43 q39|) q35)) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ)
          (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Frame.meter (q2 (q4.run (q6.run (q11.run (q17.run (q24.run (q32.run (q36.run
          (q40.run i))))))))) (q12 (q17.run (q24.run (q32.run (q36.run (q40.run i)))))) (q18 (q24.run (q32.run (q36.run (q40.run i))))) (q33 (q36.run (q40.run i))) (q41 i)|) (q37 (q40.run i)))) : ℝ) (Sigma.snd (β := fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Frame.meter (q2 (q4.run (q6.run (q11.run (q17.run (q24.run (q32.run (q36.run (q40.run i))))))))) (q12 (q17.run
          (q24.run (q32.run (q36.run (q40.run i)))))) (q18 (q24.run (q32.run (q36.run (q40.run i))))) (q33 (q36.run (q40.run i))) (q41 i)|) (q37 (q40.run i))) : ℝ)) := (fun (q39 : Obj.El Oracle.Worlds) (q40 : Reidx q36.stage)
        (q41 : ShelfModel.Sample → Oracle.World) (q42 : Rep q40.stage q39 q41) => let q44 := (ieval q43 q39 :); have q45 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q44 :); have q53 := (fun (q46 : ShelfModel.Stage) =>
        have q51 := (fun (q47 : ShelfModel.Sample → ℝ) (q48 : Rep q46 q44 q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q44 _ q47 (@Transfer.Prog.models_empty q46) q48 :); have q50 := (Transfer.Prog.fits _
        (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q49 (@Transfer.tr_std q46 Type ℝ) :); (Transfer.doneBase q46 _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type ℝ) q51 :) :); have q54 := (Rep.reidx
        (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q20 q24) q32) q36) q40 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run (q17.run
        (q24.run (q32.run (q36.run (q40.run i))))))))) (@Transfer.Prog.models_empty q40.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q7 (q11.run (q17.run (q24.run (q32.run
        (q36.run (q40.run i))))))) q55 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _ q28 q32) q36) q40) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Label) (P z) _ p _ (fun i => q12 (q17.run
        (q24.run (q32.run (q36.run (q40.run i)))))) q56 (Rep.reidx q57 q40) :); have q59 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q18 q19 q24) q32) q36) q40 :); have q60 := (Transfer.Prog.models_push _
        (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Ore z a) _ x _ (fun i => q18 (q24.run (q32.run (q36.run (q40.run i))))) q58 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) (Voices z a) _ r _ (fun i => q25 (q32.run
        (q36.run (q40.run i)))) q60 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q25 q26 q32) q36) q40) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) (Cmd z r) _ t _ (fun i => q33
        (q36.run (q40.run i))) q61 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q33 q34 q36) q40) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@meter._proof_1 z a r p x t) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q40.stage) (@Transfer.tr_std q40.stage Type Oracle.World) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q64 (@Transfer.tr_std q40.stage Type ℝ) :); have q66 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds
        (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) q43 (fun i =>
        ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => Frame.meter (q2 (q4.run (q6.run (q11.run (q17.run (q24.run (q32.run (q36.run (q40.run i))))))))) (q12 (q17.run (q24.run (q32.run (q36.run (q40.run i)))))) (q18 (q24.run (q32.run (q36.run
        (q40.run i))))) (q33 (q36.run (q40.run i)))) q65 q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q39 _ q41 q66 q42 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds
        (fixed ℝ) q43 q39) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q44 _ (fun i => Frame.meter (q2 (q4.run (q6.run (q11.run (q17.run (q24.run (q32.run (q36.run (q40.run i))))))))) (q12 (q17.run (q24.run
        (q32.run (q36.run (q40.run i)))))) (q18 (q24.run (q32.run (q36.run (q40.run i))))) (q33 (q36.run (q40.run i))) (q41 i)) (@Transfer.Prog.models_empty q40.stage) q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q53) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|q44|) _ (fun i => |Frame.meter (q2 (q4.run (q6.run (q11.run (q17.run (q24.run (q32.run (q36.run (q40.run i))))))))) (q12
        (q17.run (q24.run (q32.run (q36.run (q40.run i)))))) (q18 (q24.run (q32.run (q36.run (q40.run i))))) (q33 (q36.run (q40.run i))) (q41 i)|) (@Transfer.Prog.models_empty q40.stage) (Transfer.rep_rewrite _ _ _ q45 _ _ q70) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q35 _ (fun i => q37 (q40.run i)) q71 (Rep.reidx q38 q40) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q72 :) :);
        (@Transfer.tr_all q36.stage Oracle.Worlds (fun i => Oracle.World) (fun w => |ieval q43 w| ≤ q35) (fun i w => |Frame.meter (q2 (q4.run (q6.run (q11.run (q17.run (q24.run (q32.run (q36.run i)))))))) (q12 (q17.run (q24.run (q32.run
        (q36.run i))))) (q18 (q24.run (q32.run (q36.run i)))) (q33 (q36.run i)) w| ≤ q37 i) (@Transfer.tr_std q36.stage Type Oracle.World) q74 :) :); have q77 := (Transfer.tr_ex _ _ (fun b => ∀ (w : Obj.El Oracle.Worlds), |ieval q43 w| ≤ b)
        (fun i b => ∀ (w : Oracle.World), |Frame.meter (q2 (q4.run (q6.run (q11.run (q17.run (q24.run (q32.run i))))))) (q12 (q17.run (q24.run (q32.run i)))) (q18 (q24.run (q32.run i))) (q33 i) w| ≤ b)
        (@Transfer.tr_std q32.stage Type ℝ) q76 :); have q81 : (∀ (q78 : ShelfModel.Sample), ∃ b, ∀ (w : Oracle.World), |Frame.meter (q2 (q4.run (q6.run (q11.run (q17.run (q24.run (q32.run q78))))))) (q12 (q17.run (q24.run (q32.run q78))))
                                                      (q18 (q24.run (q32.run q78))) (q33 q78) w| ≤ b) := (fun (q78 : ShelfModel.Sample) => let q79 := (q17.run (q24.run (q32.run q78)) :); (@q0 (q2 (q4.run (q6.run (q11.run q79)))) (q7
        (q11.run q79)) (q12 q79) (q18 (q24.run (q32.run q78))) (q25 (q32.run q78)) (q33 q78) :) :); (Transfer.doneBase q32.stage _ (Transfer.finish (Oracle.Bounded q43) _ q77 q81) :) :); (Transfer.discharge _ _ (Cmd z r) _ _ q31 q83 :) :);
        (Transfer.discharge _ _ (Voices z a) _ _ q23 q84 :) :); (Transfer.discharge _ _ (Ore z a) _ _ q16 q85 :) :); (Transfer.discharge _ _ (P z) _ _ q10 q86 :) :); (Transfer.discharge _ _ (shapes z) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q87 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q91 :)
      exact Transfer.doneClose _ _ q93); clear p x r t; intro F capture p x r t); exact F.meter_capped p x t

theorem joint_bounded (x : z.Ore a) (r : z.Voices a) :
    Oracle.Bounded (z.joint x r) := by (suffices q0 : ∀ (F : Frame), ∀ (capture : Shape F.g), ∀ (x7 : Bundle F.C capture), ∀ (x8 : Voice capture), @Exists ℝ (fun (b : ℝ) => ∀ (w : Oracle.World), @LE.le ℝ _
                                          (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Frame.joint F x7 x8 w)) b) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q67 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2
                                             (q4.run i) = q2 (q4.run i)) => have q65 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) =>
                                             have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :);
                                             have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q10 :);
                                             have q64 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q6.run (q12.run i)))).C (q7 (q12.run i))) (q14 : Rep q12.stage x q13) =>
                                             have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx
                                             (Rep.reidx q3 q4) q6) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q7 (q12.run i)) q15 (@Rep.reidx _ _ _ a.val q7 q8 q12) :);
                                             have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q16 :); have q63 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Voice (q7 (q12.run (q18.run i))))
                                             (q20 : Rep q18.stage r q19) => have q57 := (fun (q21 : Obj.El (fixed ℝ)) (q22 : Reidx q18.stage) (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q22.stage q21 q23) =>
                                             have q55 : (∀ (q25 : Obj.El Oracle.Worlds) (q26 : Reidx q22.stage) (q27 : ShelfModel.Sample → Oracle.World), Rep q26.stage (α := fun (i : ShelfModel.Sample) =>
                                               Oracle.World) q25 q27 → Transfer.Tr q26.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun
                                               (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ)
                                               (fixed ℝ) Transfer.Prog.empty |ieval (joint z x r) q25|) q21)) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) =>
                                               ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Frame.joint (q2 (q4.run (q6.run (q12.run (q18.run (q22.run (q26.run i))))))) (q13 (q18.run (q22.run
                                               (q26.run i)))) (q19 (q22.run (q26.run i))) (q27 i)|) (q23 (q26.run i)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                               (ρ : Unit) => ℝ) () |Frame.joint (q2 (q4.run (q6.run (q12.run (q18.run (q22.run (q26.run i))))))) (q13 (q18.run (q22.run (q26.run i)))) (q19 (q22.run (q26.run i))) (q27 i)|) (q23
                                               (q26.run i))) : ℝ)) := (fun (q25 : Obj.El Oracle.Worlds) (q26 : Reidx q22.stage) (q27 : ShelfModel.Sample → Oracle.World) (q28 : Rep q26.stage q25 q27) => let q29 := (ieval
                                             (joint z x r) q25 :); have q30 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q29 :); have q38 := (fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → ℝ)
                                             (q33 : Rep q31 q29 q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q29 _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℝ)
                                             (fun ρ => |ρ.2|) _ (fixed ℝ) _ q34 (@Transfer.tr_std q31 Type ℝ) :); (Transfer.doneBase q31 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℝ) q36 :) :);
                                             have q39 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (joint z x r) q25 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run
                                             (q18.run (q22.run (q26.run i))))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
                                             (Rep.reidx q3 q4) q6) q12) q18) q22) q26) :); have q41 := (Rep.reidx (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q7 q8 q12) q18) q22) q26 :);
                                             have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q7 (q12.run (q18.run (q22.run (q26.run i))))) q40 q41 :); have q43 := (Transfer.Prog.models_push _
                                             (fun ρ => Bundle ρ.1.2.C ρ.2) (Ore z a) _ x _ (fun i => q13 (q18.run (q22.run (q26.run i)))) q42 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q13 q14 q18) q22) q26) :);
                                             have q44 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Voices z a) _ r _ (fun i => q19 (q22.run (q26.run i))) q43 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q19 q20 q22) q26) :);
                                             have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@joint._proof_1 z a x r) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i =>
                                             Oracle.World) (@Transfer.Prog.models_empty q26.stage) (@Transfer.tr_std q26.stage Type Oracle.World) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                             (fixed ℝ) _ (fun i => ℝ) q46 (@Transfer.tr_std q26.stage Type ℝ) :); have q48 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                                             (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                             (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (joint z x r) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => Frame.joint (q2 (q4.run (q6.run (q12.run (q18.run
                                             (q22.run (q26.run i))))))) (q13 (q18.run (q22.run (q26.run i)))) (q19 (q22.run (q26.run i)))) q47 q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ρ.1.1.2) Oracle.Worlds _ q25 _ q27 q48 q28 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q29 _ (fun i => Frame.joint (q2 (q4.run (q6.run (q12.run (q18.run (q22.run
                                             (q26.run i))))))) (q13 (q18.run (q22.run (q26.run i)))) (q19 (q22.run (q26.run i))) (q27 i)) (@Transfer.Prog.models_empty q26.stage) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q49) :);
                                             have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|q29|) _ (fun i => |Frame.joint (q2 (q4.run
                                             (q6.run (q12.run (q18.run (q22.run (q26.run i))))))) (q13 (q18.run (q22.run (q26.run i)))) (q19 (q22.run (q26.run i))) (q27 i)|) (@Transfer.Prog.models_empty q26.stage)
                                             (Transfer.rep_rewrite _ _ _ q30 _ _ q51) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q21 _ (fun i => q23 (q26.run i)) q52 (Rep.reidx q24 q26) :);
                                             (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :) :); (@Transfer.tr_all q22.stage Oracle.Worlds (fun i => Oracle.World) (fun w => |ieval (joint z x r) w| ≤ q21) (fun i w =>
                                             |Frame.joint (q2 (q4.run (q6.run (q12.run (q18.run (q22.run i)))))) (q13 (q18.run (q22.run i))) (q19 (q22.run i)) w| ≤ q23 i) (@Transfer.tr_std q22.stage Type Oracle.World) q55 :) :);
                                             have q58 := (Transfer.tr_ex _ _ (fun b => ∀ (w : Obj.El Oracle.Worlds), |ieval (joint z x r) w| ≤ b) (fun i b => ∀ (w : Oracle.World), |Frame.joint (q2 (q4.run (q6.run (q12.run (q18.run i)))))
                                             (q13 (q18.run i)) (q19 i) w| ≤ b) (@Transfer.tr_std q18.stage Type ℝ) q57 :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run (q12.run (q18.run q59))))) (q7 (q12.run
                                             (q18.run q59))) (q13 (q18.run q59)) (q19 q59) :); have q62 := (Transfer.finish (Oracle.Bounded (joint z x r)) _ q58 q61 :); (Transfer.doneBase q18.stage _ q62 :) :); (Transfer.discharge _ _
                                             (Voices z a) _ _ q17 q63 :) :); (Transfer.discharge _ _ (Ore z a) _ _ q11 q64 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                             (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q65 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q67 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q69 :)
                                           exact Transfer.doneClose _ _ q71); clear x r; intro F capture x r); exact F.joint_capped x r

theorem clear_of {x : z.Ore a} (hx : z.Fine x) {r}
    (h : ∀ w, z.Good w → z.joint x r w ≤ₐ[z.G.v] z.normOre x) :
    z.Clear x r :=
  ⟨hx,fun ω => z.eval_le ω (z.joint_bounded x r) h⟩
