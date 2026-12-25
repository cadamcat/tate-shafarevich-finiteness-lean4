-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Stamp
public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Op.Cost
public import OAI.NumberTheory.ShaFiniteness.Op.Port
import OAI.NumberTheory.RankCircuits.Place.Complete

/-!
## Clearing denominators of matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Op Real

namespace Clears

variable {S : Obj.{0}} {K : Type} [Field K] [HIdx S] {n : ℕˢ}
    {X Y : Op S K Gate} {a b : ℝ}

lemma mono (h : Clears n a X) (hle : a ≤ b) : Clears n b X := by
  obtain ⟨x,hx,c,d,e,f⟩ := h
  exact ⟨x,hx,c,d.trans hle,e,f.trans hle⟩

lemma rat (h : Clears n a X) : X.Rat n := by
  obtain ⟨x,hx,c,-,e,-⟩ := h
  exact ⟨x,hx,c,e⟩

variable [NumberField K]

lemma free (h : X.Good n) (hz : X.cost n = 0) : Clears n 0 X :=
  ⟨1,one_ne_zero,by simpa [hz]⟩

lemma mul [Fits S n] (h : Clears n a X) (h' : Clears n b Y) :
    Clears n (a+b) (X*Y) := by
  obtain ⟨x,hx,c,d,e,f⟩ := h
  obtain ⟨y,hy,i,j,k,l⟩ := h'
  refine ⟨x*y,mul_ne_zero hx hy,?_⟩
  dsimp only
  rw [scalar_mul,(scalar_commute y X).mul_mul_mul_comm]
  exact ⟨c.mul i,(c.cost_mul_le i).trans (add_le_add d j),
    e.mul k,(e.cost_mul_le k).trans (add_le_add f l)⟩

end Clears

variable {K : Amb}

lemma Tag.mono {ι : Type*} {B : Matrix ι ι K} {a b} (h : Tag B a) (hle : a ≤ b) :
    Tag B b := by
  obtain ⟨f,x,y,z,t⟩ := h
  exact ⟨f,x,y,z.trans hle,t⟩

variable [NumberField K]

open OAI.NumberTheory.RankCircuits.Divisor in
private lemma batch {f : World → ℝ} (hf : ∀ w, 0 ≤ f w)
    (s : Finset K) (h : ∀ w x, x ∈ s → w.v x ≤ exp (f w)) :
    ∃ D : Divisor K, 0 ≤ D ∧ (∀ w, D (place K w) ≤ f w) ∧ ∀ x ∈ s, D.Cost x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0,le_rfl,hf,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨D,hD,hfD,hs⟩ := ih fun w y hy => h w y (Finset.mem_insert_of_mem hy)
    refine ⟨prin x ⊔ D,le_sup_of_le_right hD,fun w => max_le ?_ (hfD w), ?_⟩
    · by_cases hx : x = 0
      · rw [hx,prin_zero]; exact hf w
      rw [prin_apply,log_le_iff_le_exp ((place K w).abs.pos hx),place_abs]
      exact h _ _ (Finset.mem_insert_self ..)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact (cost_prin y).mono le_sup_left
    · exact (hs y hy).mono le_sup_right

open OAI.NumberTheory.RankCircuits.Divisor in
private lemma clear_tag {ι : Type*} [Fintype ι] {B : Matrix ι ι K} {a : ℝ}
    (h : Tag B a) :
    0 ≤ a ∧ ∃ x : K, x ≠ 0 ∧ (arch (a + adelicCost K)).Cost x ∧
      ∀ i j, (arch (a + adelicCost K)).Cost (x * B i j) := by
  classical
  let s := Finset.univ.image (fun p : ι × ι => B p.1 p.2)
  obtain ⟨f,hf,hf0,ha,hB⟩ := h
  have hs : ∀ w x, x ∈ s → w.v x ≤ exp (f w) := by
    intro w x hx
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hx
    exact hB ..
  obtain ⟨D,hD,kD,cD⟩ := batch hf0 s hs
  have hd : D.deg ≤ a := by
    rw [deg_def, ← asum_spec K D.val D.cofinite]
    exact (asum_mono (.place D.cofinite) hf kD).trans ha
  let := OAI.NumberTheory.RankCircuits.placeAPI
  obtain ⟨x,hx,hc⟩ := (arch (a + adelicCost K) - D).small
    (by rw [deg_sub,deg_arch]; linarith only [hd])
  refine ⟨(asum_nonneg hf hf0).trans ha,x,hx,hc.mono (sub_le_self _ hD),fun i j => ?_⟩
  simpa using hc.mul (cD (B i j) (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _,rfl⟩))

variable {S A : Obj.{0}}

omit [NumberField K] in
def HTag (M : HMatrix A A K) (x : ℝˢ) : Prop := Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) ↥K) × ℝ) (fun ρ => Tag (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) ↥K) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) ↥K) (HMatrix A A ↥K)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) M) x)

variable {n : ℕˢ} [HIdx S]

omit [NumberField K] [HIdx S] in
lemma HTag.inflate {M : HMatrix A A K} {x} (h : HTag M x) (p : HP S A) :
    HTag (hpInflate p M) x := by
  (suffices q0 : ∀ {A : Type} {M : Matrix A A ↥K} {x : ℝ}, Tag M x → ∀ {S : Type} (p : Port S A), Tag (Port.infM p M) x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q11 := HMatrix A A ↥K
      have q29 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q30 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q29)
      have q31 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q30
      have q32 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q31
      have q33 := @hpInflate._proof_1 S A ↥K (ZeroMemClass.zero K) p M
      have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥K) _ _ q6 :); have q50 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Matrix
        (q2 (q8.run i)) (q2 (q8.run i)) ↥K) (q10 : Rep q8.stage M q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ↥K) q11 _ M _ q9 q14 q10 :); have q48 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q8.stage x q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ x _ q12 q15 q13 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => Tag ρ.1.2 ρ.2) _ _ q16 :); have q47 := (fun (q18 : Reidx q8.stage) (q19 : ∀ (i : ShelfModel.Sample), Tag (q9 (q18.run i)) (q12 (q18.run i))) =>
        have q45 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q18.stage S q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q20 (@Transfer.Prog.models_empty q18.stage) q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q3 q8) q18) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q23 :);
        have q44 := (fun (q25 : Reidx q18.stage) (q26 : (i : ShelfModel.Sample) → Port (q20 (q25.run i)) (q2 (q8.run (q18.run (q25.run i))))) (q27 : Rep q25.stage p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q21 q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q18.run (q25.run i)))) q28 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q18) q25) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ p _ q26 q34 q27 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥K) q11 _ M _ (fun i => q9
        (q18.run (q25.run i))) q35 (Rep.reidx (@Rep.reidx _ q11 _ M q9 q10 q18) q25) :); have q37 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ↥K) (HMatrix S S ↥K)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (hpInflate p M) (fun i => ⟨PUnit.unit, q20 (q25.run i)⟩) (fun i => Port.infM (q26 i) (q9 (q18.run (q25.run i)))) q28
        (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q36) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q12 (q18.run (q25.run i))) q37 (Rep.reidx (Rep.reidx q13 q18) q25) :);
        have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => Tag ρ.1.2 ρ.2) _ _ q38 :); have q42 := (fun (q40 : ShelfModel.Sample) => @q0 _ _ _ (q19 (q25.run q40)) (q20 (q25.run q40)) (q26 q40) :); have q43 := (Transfer.finish (HTag
        (hpInflate p M) x) _ q39 q42 :); (Transfer.doneBase q25.stage _ q43 :) :); (Transfer.discharge _ _ (HP S A) _ _ q24 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage (Type 1) Type) q45 :) :);
        (Transfer.dischargeProof _ _ _ h _ q17 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q48 :) :); (Transfer.discharge _ _ q11 _ _ q7 q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :)
      exact Transfer.doneClose _ _ q53); clear S A inflate M x h p; intro A M x h S p)
  obtain ⟨f,hf,a,b,c⟩ := h
  refine ⟨f,hf,a,b,fun w i j => ?_⟩
  rw [Port.infM,Port.vary,Matrix.of_apply]
  split
  · exact c ..
  · simp [exp_nonneg]

open OAI.NumberTheory.RankCircuits.Divisor in
lemma HTag.clears_matrix [Fits S n] {M : HMatrix S S K} {a c}
    (h : HTag M a) (hc : HasSt (a / n) c) :
    Clears n c (ofMatrix M) := by
  let t := a + std (adelicCost K)
  have ht : HasSt (t / n) c := by
    unfold t
    rw [add_div]
    simpa using hc.add (st_std_div (Fits.large S (n := n)) (adelicCost K))
  have H : 0 ≤ a ∧ ∃ x : Hy K, x ≠ 0 ∧ hIntegral x ∧ archBdd x t ∧
      ∀ i j, hIntegral (x * M i j) ∧ archBdd (x * M i j) t := by
    unfold t
    have hs : HFinite S := inferInstance
    (suffices q0 : ∀ {x15 : Type}, ∀ {x16 : Matrix x15 x15 ↥K}, ∀ {x17 : ℝ}, (Tag x16 x17) → (Finite x15) → @And (0 ≤ x17) (@Exists ↥K (fun (x : ↥K) => @And (¬x = 0) (@And (@IsIntegral ℤ ↥K _ _ (Ring.toIntAlgebra ↥K) x) (@And
       (∀ (v : Arch ↥K), ‖DFunLike.coe v x‖ ≤ rexp (x17 + adelicCost ↥K)) (∀ (i : x15), ∀ (j : x15), @And (@IsIntegral ℤ ↥K _ _ (Ring.toIntAlgebra ↥K) (x * x16 i j)) (∀ (v : Arch ↥K), ‖DFunLike.coe v (x * x16 i j)‖ ≤ rexp
       (x17 + adelicCost ↥K))))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ _
        let q10 := HMatrix S S ↥K
        let q29 := fixed ↥K
        have q30 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q31 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q30)
        have q32 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q31
        have q33 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q32
        let q36 := std (adelicCost ↥K)
        let q38 := a + q36
        have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥K) _ _ q5 :);
          have q84 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) ↥K) (q9 : Rep q7.stage M q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
          (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ↥K) q10 _ M _ q8 q13 q9 :); have q82 := (fun (q11 : ShelfModel.Sample → ℝ)
          (q12 : Rep q7.stage a q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q11 q14 q12 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Tag ρ.1.2 ρ.2) _ _ q15 :); have q81 := (fun
          (q17 : Reidx q7.stage) (q18 : ∀ (i : ShelfModel.Sample), Tag (q8 (q17.run i)) (q11 (q17.run i))) => have q19 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx q3 q7) q17))) :); have q80 := (fun (q20 : Reidx q17.stage) (q21 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q17.run (q20.run i))))) =>
          have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage ℝ 0) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _
          (fun i => q11 (q17.run (q20.run i))) q22 (Rep.reidx (Rep.reidx q12 q17) q20) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q75 := (fun (q25 : Hy ↥K) (q26 : Reidx q20.stage)
          (q27 : ShelfModel.Sample → ↥K) (q28 : Rep q26.stage q25 q27) => have q34 := (Transfer.tr_eq _ _ _ _ _ _ q28 (@Transfer.tr_std q26.stage ↥K 0) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ↥K) q29 _ q25 _ q27
          (@Transfer.Prog.models_empty q26.stage) q28 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd a q36) _ (@Transfer.Prog.models_push _ _ _ _ _ q36 _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ a _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ a _ (Rep.reidx (Rep.reidx q12 q17) q20) q26)) (@Transfer.tr_std _ ℝ _)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q38 _
          (fun i => q11 (q17.run (q20.run (q26.run i))) + adelicCost ↥K) q35 q37 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch ↥K), ‖DFunLike.coe v ρ.1.2‖ ≤ rexp ρ.2) _ _ q39 :); have q41 := (Rep.reidx (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q7) q17) q20) q26 :); have q71 := (fun (q42 : Obj.El S) (q43 : Reidx q26.stage) (q44 : (i : ShelfModel.Sample) → q2 (q7.run (q17.run (q20.run (q26.run (q43.run i)))))) (q45 : Rep q43.stage q42 q44) =>
          have q54 := (Rep.reidx (@Rep.reidx _ q10 _ M _ (@Rep.reidx _ q10 _ M _ (@Rep.reidx _ q10 _ M q8 q9 q17) q20) q26) q43 :); have q69 := (fun (q46 : Obj.El S) (q47 : Reidx q43.stage) (q48 : (i : ShelfModel.Sample) → q2 (q7.run
          (q17.run (q20.run (q26.run (q43.run (q47.run i))))))) (q49 : Rep q47.stage q46 q48) => have q50 := (@instMulHy._proof_1 ↥K instDistribOfSemiring.toMul q25 (HMatrix.entry M q42 q46) :); have q51 := (Transfer.Prog.models_push _
          (fun ρ => ↥K) q29 _ q25 _ (fun i => q27 (q43.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q28 q43) q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q17.run (q20.run (q26.run (q43.run (q47.run i))))))) (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ q41 q43) q47) :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q17.run (q20.run (q26.run (q43.run (q47.run i))))))) q52 (Rep.reidx (@Rep.reidx _ _ _ S _ q41 q43) q47) :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥K) q10 _ M _ (fun i => q8 (q17.run (q20.run (q26.run (q43.run (q47.run i)))))) q53 (Rep.reidx q54 q47) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) S _ q42 _ (fun i => q44 (q47.run i)) q55 (@Rep.reidx _ S _ q42 q44 q45 q47) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q46 _ q48 q56 q49 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HMatrix.entry._proof_1 S S ↥K M q42 q46) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ↥K) q29 _ (HMatrix.entry M q42 q46) _ (fun i => q8 (q17.run (q20.run (q26.run (q43.run (q47.run i))))) (q44 (q47.run i))
          (q48 i)) q51 q58 :); let q60 := (q25 * HMatrix.entry M q42 q46 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ↥K) q29 _ q60 _ (fun i => q27 (q43.run (q47.run i)) * q8 (q17.run (q20.run (q26.run (q43.run (q47.run i)))))
          (q44 (q47.run i)) (q48 i)) (@Transfer.Prog.models_empty q47.stage) (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q59) :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q61 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q11 (q17.run (q20.run (q26.run (q43.run (q47.run i)))))) (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _
          (@Rep.reidx _ _ _ a _ (Rep.reidx (Rep.reidx q12 q17) q20) q26) q43) q47) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q36 _ (fun i => adelicCost ↥K) q63 (@Transfer.tr_std _ ℝ _) :);
          have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd a q36) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q38 _ (fun i => q11 (q17.run (q20.run (q26.run (q43.run
          (q47.run i))))) + adelicCost ↥K) q61 q65 :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch ↥K), ‖DFunLike.coe v ρ.1.2‖ ≤ rexp ρ.2) _ _ q66 :); (Transfer.tr_and (hIntegral q60) (archBdd q60 q38) _ _ q62 q67 :) :);
          (Transfer.tr_all _ _ (fun j => hIntegral (q25 * HMatrix.entry M q42 j) ∧ archBdd (q25 * HMatrix.entry M q42 j) q38) (fun i j => IsIntegral ℤ (q27 (q43.run i) * q8 (q17.run (q20.run (q26.run (q43.run i))))
          (q44 i) j) ∧ ∀ (v : Arch ↥K), ‖DFunLike.coe v (q27 (q43.run i) * q8 (q17.run (q20.run (q26.run (q43.run i)))) (q44 i) j)‖ ≤ rexp (q11 (q17.run (q20.run (q26.run (q43.run i)))) + adelicCost ↥K))
          (@Rep.reidx _ _ _ S _ q41 q43) q69 :) :); have q72 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S), hIntegral (q25 * HMatrix.entry M i j) ∧ archBdd (q25 * HMatrix.entry M i j) q38) (fun i i_1 => ∀ (j : q2 (q7.run (q17.run
          (q20.run (q26.run i))))), IsIntegral ℤ (q27 i * q8 (q17.run (q20.run (q26.run i))) i_1 j) ∧ ∀ (v : Arch ↥K), ‖DFunLike.coe v (q27 i * q8 (q17.run (q20.run (q26.run i))) i_1 j)‖ ≤ rexp (q11 (q17.run (q20.run
          (q26.run i))) + adelicCost ↥K)) q41 q71 :); have q73 := (Transfer.tr_and (hIntegral q25) _ _ _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q29 _ q25 _ q27 (@Transfer.Prog.models_empty _) q28))
          (Transfer.tr_and (archBdd q25 q38) _ _ _ q40 q72) :); (Transfer.tr_and _ _ _ _ (Transfer.tr_not _ _ q34) q73 :) :); have q76 := (Transfer.tr_ex _ _ (fun x => x ≠ 0 ∧ hIntegral x ∧ archBdd x q38 ∧ ∀ (i j : Obj.El S), hIntegral
          (x * HMatrix.entry M i j) ∧ archBdd (x * HMatrix.entry M i j) q38) (fun i x => ¬x = 0 ∧ IsIntegral ℤ x ∧ (∀ (v : Arch ↥K), ‖DFunLike.coe v x‖ ≤ rexp (q11 (q17.run (q20.run i)) + adelicCost ↥K)) ∧ ∀ (i_1 j : q2 (q7.run (q17.run
          (q20.run i)))), IsIntegral ℤ (x * q8 (q17.run (q20.run i)) i_1 j) ∧ ∀ (v : Arch ↥K), ‖DFunLike.coe v (x * q8 (q17.run (q20.run i)) i_1 j)‖ ≤ rexp (q11 (q17.run (q20.run i)) + adelicCost ↥K))
          (@Transfer.tr_std q20.stage Type ↥K) q75 :); have q78 := (fun (q77 : ShelfModel.Sample) => q0 (q18 (q20.run q77)) (q21 q77) :); have q79 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q24 q76) q78 :);
          (Transfer.doneBase q20.stage _ q79 :) :); (Transfer.dischargeProof _ _ _ hs _ q19 q80 :) :); (Transfer.dischargeProof _ _ _ h _ q16 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q82 :) :);
          (Transfer.discharge _ _ q10 _ _ q6 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q85 :)
        exact Transfer.doneClose _ _ q87); rename_i qc1 qc0; clear S qc1 clears_matrix qc0 M a h hc t ht hs; intro S M a h hs)
    let := Fintype.ofFinite S
    obtain ⟨z,x,hx,y,k⟩ := clear_tag h
    rw [cost_arch] at y
    exact ⟨z,x,hx,y.1,y.2,fun i j => cost_arch.mp (k i j)⟩
  obtain ⟨ha,x,hx,hi,hb,hm⟩ := H
  have c0 : 0 ≤ c := (HasSt.zero.le hc).mpr (.of_le (div_nonneg ha (cast_nonneg _)))
  have hs := (bdd_scalar hb).good (S := S) (G := Gate) (pure_scalar _).supp
    (integral_scalar hi) ht c0
  refine ⟨x,hx,hs.1,hs.2,Bdd.good ?_
    ((pure_scalar x).mul (pure_ofMatrix M)).supp ?_ ht c0⟩
  · apply bdd_iff.mpr
    intro i j g
    rw [coeff_scalar_mul,coeff_ofMatrix]
    split
    · exact (hm i j).2
    rw [mul_zero]
    (suffices q0 : ∀ {a : ℝ} (v : Arch ↥K), ‖DFunLike.coe v 0‖ ≤ rexp (a + adelicCost ↥K) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ _ _
        have q5 := @instAddHy._proof_1 ℝ Real.instAdd a (std (adelicCost ↥K))
        have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ↥K) (fixed ↥K) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ↥K 0) :); have q11 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ q5 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ a _ q2
          (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℝ _)) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ (fun i => q2 i + adelicCost ↥K) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ∀ (v : Arch ↥K), ‖DFunLike.coe v ρ.1.2‖ ≤ rexp ρ.2) _ _ q7 :); have q10 := (Transfer.finish (@archBdd ↥K _ 0 t) _ q8 (fun (q9 : ShelfModel.Sample) => @q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
        exact Transfer.doneClose _ _ q13); clear a h hc t ht ha hb hm; intro a); simp [exp_nonneg]
  · apply integral_iff.mpr
    intro i j g
    rw [coeff_scalar_mul,coeff_ofMatrix]
    split
    · exact (hm i j).1
    rw [mul_zero]; (suffices q0 : @IsIntegral Int (↥K) Int.instCommRing (@DivisionRing.toRing (↥K) (@Field.toDivisionRing (↥K) (@IntermediateField.toField _root_.Rat Complex Rat.instField Complex.instField
                      (@DivisionRing.toRatAlgebra Complex (@Field.toDivisionRing Complex Complex.instField) Complex.instCharZero) K))) (@Ring.toIntAlgebra (↥K) (@DivisionRing.toRing (↥K) (@Field.toDivisionRing (↥K)
                      (@IntermediateField.toField _root_.Rat Complex Rat.instField Complex.instField (@DivisionRing.toRatAlgebra Complex (@Field.toDivisionRing Complex Complex.instField) Complex.instCharZero) K)))) (@OfNat.ofNat (↥K)
                      (nat_lit 0) (@Zero.toOfNat0 (↥K) (@AddZero.toZero (↥K) (@AddZeroClass.toAddZero (↥K) (@AddMonoid.toAddZeroClass (↥K) (@AddCommMonoid.toAddMonoid (↥K) (@Semiring.toAddCommMonoid (↥K) (@DivisionSemiring.toSemiring (↥K)
                      (@Semifield.toDivisionSemiring (↥K) (@Field.toSemifield (↥K) (@IntermediateField.toField _root_.Rat Complex Rat.instField Complex.instField (@DivisionRing.toRatAlgebra Complex
                      (@Field.toDivisionRing Complex Complex.instField) Complex.instCharZero) K))))))))))) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                       have q3 := Transfer.Prog.models_push _ (fun ρ => ↥K) (fixed ↥K) _ 0 _ (fun i => 0) q2 (@Transfer.tr_std ShelfModel.Stage.first ↥K 0)
                       have q4 := Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q3
                       exact Transfer.finish (@hIntegral ↥K _ 0) _ q4 (fun (q1 : ShelfModel.Sample) => q0))); exact isIntegral_zero

variable [Fits S n] {M : HMatrix A A K}

lemma HTag.clears {c : ℝ} (h : HTag M (n * std c)) (p : HP S A) :
    Clears n c (Op.inflate p (ofMatrix M)) := by
  rw [inflate_ofMatrix]
  refine (h.inflate p).clears_matrix ?_
  rw [mul_comm,mul_div_cancel_right₀ _ (cast_pos (Fits.large S)).ne']
  exact .of_std _

lemma HTag.rat {a} (h : HTag M a) (ha : a ≼ (n:ℝˢ)) (p : HP S A) :
    (Op.inflate p (ofMatrix M) : Op S K Gate).Rat n := by
  rw [inflate_ofMatrix]
  exact ((h.inflate p).clears_matrix (has_sts (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Tropic.Step.one q5
                                                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                   let q11 := Tropic.Step.two q5
                                                   have q14 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => a / hnatCast n) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3
                                                     (fun h => Tropic.Op.inv q5 (hnatCast n)) fun h => a)) }) 2 (hnatCast n) 11 rfl rfl
                                                   have q15 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => a / hnatCast n) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3
                                                     (fun h => Tropic.Op.inv q5 (hnatCast n)) fun h => a)) }) 3 (Tropic.Op.inv q5 (hnatCast n)) 11 rfl rfl
                                                   have q16 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Op.inv q5 (hnatCast n))
                                                   have q20 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => a / hnatCast n) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3
                                                     (fun h => Tropic.Op.inv q5 (hnatCast n)) fun h => a)) }) 0 q6 11 rfl rfl
                                                   have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => a / hnatCast n) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3
                                                     (fun h => Tropic.Op.inv q5 (hnatCast n)) fun h => a)) }) 1 (a / hnatCast n) 11 rfl rfl
                                                   have q22 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => a / hnatCast n) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3
                                                     (fun h => Tropic.Op.inv q5 (hnatCast n)) fun h => a)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                                   have q24 := fun (q1 : ¬Grow 2 (a / hnatCast n) 1) => have q12 := (fun (q9 : Tropic.Good q5 false false a) => have q10 := (Tropic.Step.prod_left q5 a (Tropic.Op.inv q5 (hnatCast n))
                                                     (a / hnatCast n) (Tropic.Op.divRow q5 a (hnatCast n)) q9 :); (Tropic.Step.cmp_z _ q11 _ q6 q1 q10 :) :); have q13 := (Tropic.Step.cmp_link q5 q11 a (hnatCast n) ha q12 :);
                                                     have q17 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q14 _ _ q15 q16 q13) :); have q18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _
                                                     (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q11 _ q17) :); have q19 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q11 _ (@Tropic.Mag.ofMul q5 _ a _
                                                     (@Tropic.spot_intro q5 _ 4 a 11 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 _ 1 _ 11 rfl rfl) (Tropic.Op.divRow q5 a (hnatCast n)) (@Tropic.Step.cmp_z q5 q11 _ q6 q1))) _
                                                     (@Tropic.Mag.weak q5 _ q11 q11 a _ (@Tropic.spot_intro q5 _ 4 a 11 rfl rfl) _ _ q14 ha q12 (@Tropic.Mag.rootMark q5 q11)) :);
                                                     have q23 := (Tropic.Mag.forceOut _ _ _ q11 _ _ q20 _ _ q21 q1 q8 _ (Tropic.Mag.plus _ _ _ _ q18 _ q19) q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                   exact Classical.byContradiction q24)))).rat

end OAI.NumberTheory.ShaFiniteness.Jets
