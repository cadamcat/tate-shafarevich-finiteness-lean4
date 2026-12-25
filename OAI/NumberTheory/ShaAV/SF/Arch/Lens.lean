-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.TestOp
public import OAI.NumberTheory.ShaAV.SF.Arch.Pattern
public import OAI.NumberTheory.ShaAV.SF.Arch.Params
public import OAI.NumberTheory.ShaFiniteness.Arch.Mesh
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import OAI.NumberTheory.RankCircuits.MW.StdFinite

/- Modified from ShaFiniteness.Arch.Lens; see also credits in ShaFiniteness. -/

/-!
# Localization of the frames

Pass `Jets.LocalizesV` to spectator matrices and the criterion `Paint.Sharp`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas NumberField

namespace OAI.NumberTheory.ShaFiniteness

variable {u : ParamV}

namespace ActDataV

variable (D : ActDataV u)

abbrev View := InfinitePlace D.K

instance : IsTotallyComplex D.K where
  isComplex v := by
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro h
    obtain ⟨i,hi⟩ := D.arena.imag
    replace hi := congrArg (InfinitePlace.embedding_of_isReal h) hi
    rw [map_pow, map_neg, map_one] at hi
    exact (sq_nonneg _ |>.trans_eq hi).not_gt (by norm_num)

instance : IsTotallyComplex D.script.K :=
  inferInstanceAs (IsTotallyComplex D.K)

def lens (v : D.View) : Xtor u.dim ≃+ Xtor u.dim := D.arena.lens v.embedding

end ActDataV

namespace Jets

open Classical

variable {K : Amb} [NumberField K] [IsGalois ℚ K] {B : ArenaV u K}
  {A : Type} [Fintype A] {d : ℕ} {point : A → u.Grid d} {t : Xtor u.dim}
  {ε τ R : ℝ} {M : Matrix A A K}

lemma LocalizesV.weaken (h : LocalizesV B point t ε τ R M) {τ' R' : ℝ}
    (hτ : τ' ≤ τ) (hR : R ≤ R') : LocalizesV B point t ε τ' R' M := by
  intro e
  obtain ⟨s,r,hs,h₁,h₂,F,hr,hb⟩ := h e
  refine ⟨s,r,hs,fun g => (h₁ g).trans hR, fun g => (h₂ g).trans hR,
    F,hr,fun x y => (hb x y).trans ?_⟩
  gcongr

lemma LocalizesV.inflate {S : Type} [Fintype S] [Nonempty S]
    (h : LocalizesV B point t ε τ R M) (p : Port S A) :
    LocalizesV B (point ∘ p.get) t ε τ R (p.infM M) := by
  intro e
  obtain ⟨s,r,hs,hs₁,hs₂,F,hr,hb⟩ := h e
  refine ⟨s,r,hs,hs₁,hs₂,p.infM F,?_,fun x y => ?_⟩
  · have : Nonempty A := (inferInstance : Nonempty S).map p.get
    apply le_of_mul_le_mul_right _ (show 0 < (Nat.card A : ℝ) by exact_mod_cast Nat.card_pos)
    rw [← Nat.cast_mul, p.rank_infM, Nat.cast_mul, mul_right_comm ε,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    gcongr
  · by_cases hc : p.Fiber x y
    · simpa [Port.infM,Port.vary,hc] using hb (p.get x) (p.get y)
    · simp [Port.infM,Port.vary,hc,Real.exp_nonneg]

end Jets

namespace Arch.FrameV
open Jets Paint

variable {D : ActDataV u} {d : ℕ}

/-- A label at each place, near the test point. Used to pass from
sharpness to matching measurements. -/
def Nearby (D : ActDataV u) (s : D.View → u.Grid d → u.Grid u.D) (t : Xtor u.dim) (R : ℝ) : Prop :=
  ∀ v (g : u.Grid d), dist (D.lens v ((g : Xtor u.dim)+t)) (s v g : Xtor u.dim) ≤ R

def Localized (F : FrameV D d) (t : Xtor u.dim) (w ε R : ℝ) : Prop :=
  ∃ src dst : D.View → u.Grid d → u.Grid u.D,
    Nearby D src 0 R ∧ Nearby D dst t R ∧
    Sharp F.point (fun v i j => dst v i = src v j) (wet D.script F.raw) w ε

private def loc {S : Obj.{0}} [HIdx S] {K : Amb}
    (p : S ⟶ᵢ fixed (u.Grid d)) (t : Xtor u.dim) (w ε R : ℝ) (M : HMatrix S S K) (n : ℕˢ)
    [NumberField K] [IsGalois ℚ K] (B : ArenaV u K) : Prop :=
  @Transfer.Prog.readProp (@Sigma ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ParamV.Grid u d)) × ℕ) (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype
    (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ParamV.Grid u d)) × ℕ) => @Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb
    (@SetLike.instMembership Amb ℂ _) K x)))) (fun (ρ : @Sigma ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ParamV.Grid u d)) × ℕ) (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype
    (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ParamV.Grid u d)) × ℕ) => @Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb
    (@SetLike.instMembership Amb ℂ _) K x)))) => @LocalizesV u K _ _ B d (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) t ε (@HMul.hMul ℝ ℝ ℝ _
    (Nat.cast (delta% (delta% ρ.1).2)) (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 10) (@instOfNatAtLeastTwo ℝ (nat_lit 10) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _
         (@Nat.instNeZeroSucc 8))))) w)) R (delta% ρ.2)) (@Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ParamV.Grid u d)) × ℕ) (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ParamV.Grid u d)) × ℕ) => @Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) K x))) (@HMatrix S S (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) K x))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ParamV.Grid u d)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → ParamV.Grid u d) (Arr S (fixed (ParamV.Grid u d))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin) p) n) M)

private abbrev MapPair (d : ℕ) (u : ParamV) := (u.Grid d → u.Grid u.D) × (u.Grid d → u.Grid u.D)

open Classical in
private def capture {S : Obj.{0}} [HIdx S]
    (p : S ⟶ᵢ fixed (u.Grid d)) (m : HMatrix S S ℂ) (t : Xtor u.dim) (w ε R : ℝ)
    (n : ℕˢ) (l : Xtor u.dim ≃+ Xtor u.dim) (s : Hy (MapPair d u)) (F : HMatrix S S ℂ) : Prop :=
  @Transfer.Prog.readProp ((_ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2)
    (delta% (delta% ρ.1).2) ℂ) × ((delta% (delta% (delta% ρ.1).1).2) → ParamV.Grid u d)) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℂ) × ℕ) (fun
    (ρ : (_ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) × ((delta% (delta% (delta% ρ.1).1).2) → ParamV.Grid u d)) × Matrix
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℂ) × ℕ) => @And (∀ (g : ParamV.Grid u d), dist (DFunLike.coe l g.val)
    ((delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).1) g).val ≤ R) (@And (∀ (g : ParamV.Grid u d), dist (DFunLike.coe l (g.val + t))
    ((delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).2) g).val ≤ R) (@And (@LE.le ℝ _ (@Nat.cast ℝ _ (@Matrix.rank (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) ℂ (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) _ (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (@HMul.hMul ℝ ℝ ℝ _ ε (@Nat.cast ℝ _ (@Fintype.card
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))))
    (∀ (x : (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)), ∀ (y : (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)), @LE.le ℝ _ (@norm ℂ _ (@HSub.hSub ℂ ℂ ℂ _ (@ite ℂ
    ((delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).2) ((delta% (delta% (delta% ρ.1).1).2) x) = (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).1)
    ((delta% (delta% (delta% ρ.1).1).2) y)) (@Subtype.instDecidableEq (Xtor u.dim) (@Membership.mem (Xtor u.dim) (@AddSubgroup (Xtor u.dim) (@Pi.addGroup (Fin (2 * u.dim)) (fun a => UnitAddCircle) (fun (i : Fin (2 * u.dim)) =>
    @QuotientAddGroup.Quotient.addGroup ℝ Real.instAddCommGroup.toAddGroup (AddSubgroup.zmultiples 1) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact gridV._proof_1))))) _ (gridV u.dim (ParamV.D u))) _ ((delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).2) ((delta% (delta% (delta% ρ.1).1).2) x)) ((delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).1) ((delta% (delta% (delta% ρ.1).1).2) y))) 0 ((delta% (delta% ρ.1).2) x y)) ((delta% (delta% (delta% (delta% ρ.1).1).1).2) x y))) (@Real.exp (@Neg.neg ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (delta% ρ.2)) (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 10) (@instOfNatAtLeastTwo ℝ (nat_lit 10) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _
         (@Nat.instNeZeroSucc 8))))) w)))))))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) × ((delta% (delta% (delta% ρ.1).1).2) → ParamV.Grid u d)) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℂ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) × ((delta% (delta% (delta% ρ.1).1).2) → ParamV.Grid u d)) (fun ρ => Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℂ) (HMatrix S S ℂ) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ParamV.Grid u d) (Arr S (fixed (ParamV.Grid u d))) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype (delta% ρ.2)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) (HMatrix S S ℂ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × MapPair d u) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj S) (Transfer.Prog.push ((_ : PUnit.{1}) × MapPair d u) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => MapPair d u) (fixed (MapPair d u)) Transfer.Prog.empty s) S) idxFin) F) p) m) n)

variable {w ε R : ℝ}

set_option maxHeartbeats 4000000 in
private lemma localized [NeZero d] {F : FrameV D d} {t : Xtor u.dim} (hw : 0 ≤ w)
    (h : loc F.point t w ε R F.raw.matrix D.n D.arena) :
    Localized F t w ε R := by
  classical
  have aux (v : D.View) :
      ∃ (s : MapPair d u), ∃ A,
        (∀ g : u.Grid d, dist (D.lens v g) (s.1 g : Xtor u.dim) ≤ R) ∧
        (∀ g : u.Grid d, dist (D.lens v (g.val + t)) (s.2 g : Xtor u.dim) ≤ R) ∧
        (rk A : ℝˢ) ≤ std ε * hcard D.S ∧
        Lip (blocked F.point (fun i j => s.2 i = s.1 j) (wet D.script F.raw v) - A)
          (D.n * std (- (10*w))) := by
    obtain ⟨s,A,hs⟩ : ∃ (s : Hy (MapPair d u)), ∃ A,
        capture F.point (wet D.script F.raw v) t w ε R D.n (D.lens v) s A := by
      unfold wet
      (suffices q0 : ∀ (capture : Type) (capture_1 : Fintype capture) (capture_2 : capture → ParamV.Grid u d) (capture_3 : ℕ) (capture_4 : Matrix capture capture (MonoidAlgebra (↥D.K) Gate)), LocalizesV D.arena capture_2 t ε
         (Nat.cast capture_3 * (OfNat.ofNat (nat_lit 10) * w)) R (Matrix.map capture_4 fun (a : MonoidAlgebra (↥D.K) Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) → ∃ (s : MapPair d u)
         (A : Matrix capture capture ℂ), (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val) (s.1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) (s.2 g).val ≤ R) ∧ Nat.cast
         (Matrix.rank A) ≤ ε * Nat.cast (Fintype.card capture) ∧ ∀ (x y : capture), ‖(if s.2 (capture_2 x) = s.1 (capture_2 y) then OfNat.ofNat (nat_lit 0) else Matrix.map (Matrix.map capture_4 fun (a : MonoidAlgebra
         (ActDataV.script D).K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) (DFunLike.coe (InfinitePlace.embedding v)) x y) - A x y‖ ≤ Real.exp (-(Nat.cast capture_3 * (OfNat.ofNat (nat_lit 10) * w))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := GermKit.U.standard Type
          let q5 := D.S
          let q9 := FintObj q5
          let q16 := Arr q5 (fixed (ParamV.Grid u d))
          have q29 := @Op.matrix._proof_1 q5 ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup F.raw
          have q32 := @ActDataV.nf u D
          have q33 := @ActDataV.gal u D
          have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
          let q47 := HMatrix q5 q5 ℂ
          let q57 := ActDataV.script D
          let q60 := opObj q57.S q57.K Gate
          have q63 := wet._proof_1 q57 F.raw v
          have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q81 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fintype (q2 (q6.run i))) (q8 : Rep q6.stage
            (I := q9) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q6.run i))) idxFin q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
            (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) q10 (@Transfer.tr_std q6.stage Type (ParamV.Grid u d)) :);
            have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q80 := (fun (q13 : Reidx q6.stage) (q14 : (i : ShelfModel.Sample) → q2 (q6.run (q13.run i)) → ParamV.Grid u d)
            (q15 : Rep q13.stage F.point q14) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q6) q13) :);
            have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q13.run i))) q19 (Rep.reidx (Rep.reidx q3 q6) q13) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra
            (↥D.K) Gate)) _ _ q20 :); have q78 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q13.stage D.n q17) => have q76 := (fun (q22 : Reidx q13.stage) (q23 : (i : ShelfModel.Sample) → Matrix (q2 (q6.run (q13.run (q22.run i)))) (q2
            (q6.run (q13.run (q22.run i)))) (MonoidAlgebra (↥D.K) Gate)) (q24 : Rep q22.stage F.raw q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q13.run (q22.run i))))
            (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) q9 _ idxFin _ (fun i => q7 (q13.run (q22.run i))) q25 (Rep.reidx
            (Rep.reidx q8 q13) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ParamV.Grid u d) q16 _ F.point _ (fun i => q14 (q22.run i)) q26 (Rep.reidx q15 q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ D.n _ (fun i => q17 (q22.run i)) q27 (Rep.reidx q18 q22) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ q29 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q23 q25 q24) :);
            have q31 := (@Transfer.Prog.models_push q22.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → ParamV.Grid u d)) × ℕ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (HMatrix q5 q5 ↥D.K) (Transfer.Prog.push
            ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → ParamV.Grid u d)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => ρ.1.2 → ParamV.Grid u d) q16 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) idxFin) F.point) D.n) (Op.matrix F.raw) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q13.run (q22.run i)))⟩, q7
            (q13.run (q22.run i))⟩, q14 (q22.run i)⟩, q17 (q22.run i)⟩) (fun i => Matrix.map (q23 i) fun a => DFunLike.coe a.coeff 1) q28 q30 :); have q35 := (Transfer.Prog.tr_readProp _ (fun
            (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → ParamV.Grid u d)) × ℕ) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) => @LocalizesV u D.K _ _ D.arena d ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 t ε
            (Nat.cast ρ.1.2 * (10 * w)) R ρ.2) _ _ q31 :); have q75 := (fun (q36 : Reidx q22.stage) (q37 : ∀ (i : ShelfModel.Sample), LocalizesV D.arena (q14 (q22.run (q36.run i))) t ε (Nat.cast (q17 (q22.run (q36.run i))) * (10 * w)) R
            (Matrix.map (q23 (q36.run i)) fun a => DFunLike.coe a.coeff 1)) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q22) q36 :); have q70 := (fun (q38 : Hy (MapPair d u)) (q39 : Reidx q36.stage)
            (q40 : ShelfModel.Sample → MapPair d u) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q13.run (q22.run (q36.run (q39.run i))))))
            (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q22) q36) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i =>
            q2 (q6.run (q13.run (q22.run (q36.run (q39.run i)))))) q42 (Rep.reidx q43 q39) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q44 :); have q65 := (Rep.reidx (Rep.reidx
            (Rep.reidx q18 q22) q36) q39 :); have q68 := (fun (q46 : Obj.El q47) (q48 : Reidx q39.stage) (q49 : (i : ShelfModel.Sample) → Matrix (q2 (q6.run (q13.run (q22.run (q36.run (q39.run (q48.run i))))))) (q2 (q6.run (q13.run (q22.run
            (q36.run (q39.run (q48.run i))))))) ℂ) (q50 : Rep q48.stage q46 q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => MapPair d u) (fixed (MapPair d u)) _ q38 _ (fun i => q40 (q48.run i))
            (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q41 q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q13.run (q22.run (q36.run (q39.run (q48.run i))))))) q51
            (@Rep.reidx _ q4 _ _ _ (Rep.reidx q43 q39) q48) :); have q53 := (Rep.reidx (@Rep.reidx _ q9 _ _ _ (@Rep.reidx _ q9 _ _ _ (Rep.reidx (Rep.reidx q8 q13) q22) q36) q39) q48 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
            Fintype ρ.2) q9 _ idxFin _ (fun i => q7 (q13.run (q22.run (q36.run (q39.run (q48.run i)))))) q52 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q47 _ q46 _ q49 q54 q50 :);
            have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ParamV.Grid u d) q16 _ F.point _ (fun i => q14 (q22.run (q36.run (q39.run (q48.run i))))) q55 (@Rep.reidx _ q16 _ F.point _ (@Rep.reidx _ q16 _ F.point _
            (@Rep.reidx _ q16 _ F.point _ (Rep.reidx q15 q22) q36) q39) q48) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57.S _ (fun i => q2 (q6.run (q13.run (q22.run (q36.run (q39.run (q48.run i)))))))
            (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q43 q39) q48) :); have q59 := (Rep.reidx (@Rep.reidx _ _ _ F.raw _ (@Rep.reidx _ _ _ F.raw q23 q24 q36) q39) q48 :);
            have q61 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra q57.K Gate)) q60 _ F.raw _ (fun i => q23 (q36.run (q39.run (q48.run i)))) q58 q59 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
            (wet._proof_1 q57 F.raw v) _ q61 :); have q64 := (@Transfer.Prog.models_push q48.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ℂ) × (ρ.1.1.2 → ParamV.Grid u d)) (fun ρ =>
            Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℂ) q47 (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => ρ.1.1.2 → ParamV.Grid u d) q16 (Transfer.Prog.push
            ((ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q47 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × MapPair d u) × Type) (fun ρ => Fintype ρ.2) q9 (Transfer.Prog.push
            ((_ : PUnit.{1}) × MapPair d u) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => MapPair d u) (fixed (MapPair d u)) Transfer.Prog.empty q38) q5) idxFin) q46) F.point) (Transfer.Prog.read
            ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra q57.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v)))
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra q57.K Gate)) q60 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q57.S) F.raw) (HMatrix q57.S q57.S ℂ) q63) (fun i =>
            ⟨⟨⟨⟨⟨PUnit.unit, q40 (q48.run i)⟩, q2 (q6.run (q13.run (q22.run (q36.run (q39.run (q48.run i))))))⟩, q7 (q13.run (q22.run (q36.run (q39.run (q48.run i)))))⟩, q49 i⟩, q14 (q22.run (q36.run (q39.run (q48.run i))))⟩) (fun i =>
            Matrix.map (Matrix.map (q23 (q36.run (q39.run (q48.run i)))) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) q56 q62 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _
            (fun i => q17 (q22.run (q36.run (q39.run (q48.run i))))) q64 (Rep.reidx q65 q48) :); (Transfer.Prog.tr_readProp _ (fun
            (ρ : (_ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ℂ) × (ρ.1.1.2 → ParamV.Grid u d)) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℂ) × ℕ) => @And (∀ (g : ParamV.Grid u d), dist
            (DFunLike.coe (ActDataV.lens D v) g.val) (ρ.1.1.1.1.1.1.2.1 g).val ≤ R) (@And (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) (ρ.1.1.1.1.1.1.2.2 g).val ≤ R) (@And (@LE.le ℝ _ (@Nat.cast ℝ _
            (@Matrix.rank ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ℂ ρ.1.1.1.1.2 _ ρ.1.1.1.2)) (@HMul.hMul ℝ ℝ ℝ _ ε (@Nat.cast ℝ _ (@Fintype.card ρ.1.1.1.1.1.2 ρ.1.1.1.1.2)))) (∀ (x y : ρ.1.1.1.1.1.2), ‖(if ρ.1.1.1.1.1.1.2.2
            (ρ.1.1.2 x) = ρ.1.1.1.1.1.1.2.1 (ρ.1.1.2 y) then 0 else ρ.1.2 x y) - ρ.1.1.1.2 x y‖ ≤ Real.exp (-(Nat.cast ρ.2 * (10 * w))))))) _ _ q66 :) :); (@Transfer.tr_ex q39.stage q47 (fun i => Matrix (q2 (q6.run (q13.run (q22.run
            (q36.run (q39.run i)))))) (q2 (q6.run (q13.run (q22.run (q36.run (q39.run i)))))) ℂ) (fun A => capture F.point (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra q57.K Gate)) (fun ρ =>
            Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
            (MonoidAlgebra q57.K Gate)) q60 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q57.S) F.raw) (HMatrix q57.S q57.S ℂ) q63) t w ε R D.n (ActDataV.lens D v) q38 A) (fun i A => (∀ (g : ParamV.Grid u d), dist
            (DFunLike.coe (ActDataV.lens D v) g.val) ((q40 i).1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) ((q40 i).2 g).val ≤ R) ∧ Nat.cast (Matrix.rank A) ≤ ε * Nat.cast (Fintype.card (q2
            (q6.run (q13.run (q22.run (q36.run (q39.run i))))))) ∧ ∀ (x y : q2 (q6.run (q13.run (q22.run (q36.run (q39.run i)))))), ‖(if (q40 i).2 (q14 (q22.run (q36.run (q39.run i))) x) = (q40 i).1 (q14 (q22.run (q36.run
            (q39.run i))) y) then 0 else Matrix.map (Matrix.map (q23 (q36.run (q39.run i))) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v)) x y) - A x y‖ ≤ Real.exp (-(Nat.cast (q17 (q22.run (q36.run
            (q39.run i)))) * (10 * w)))) q45 q68 :) :); have q71 := (@Transfer.tr_ex q36.stage (fixed (MapPair d u)) (fun i => MapPair d u) (fun s => ∃ A, capture F.point (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
            (MonoidAlgebra q57.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
            Matrix ρ.2 ρ.2 (MonoidAlgebra q57.K Gate)) q60 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q57.S) F.raw) (HMatrix q57.S q57.S ℂ) q63) t w ε R D.n (ActDataV.lens D v) s A) (fun i s =>
            ∃ A, (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val) (s.1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) (s.2 g).val ≤ R) ∧ Nat.cast
            (Matrix.rank A) ≤ ε * Nat.cast (Fintype.card (q2 (q6.run (q13.run (q22.run (q36.run i)))))) ∧ ∀ (x y : q2 (q6.run (q13.run (q22.run (q36.run i))))), ‖(if s.2 (q14 (q22.run (q36.run i)) x) = s.1 (q14 (q22.run
            (q36.run i)) y) then 0 else Matrix.map (Matrix.map (q23 (q36.run i)) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v)) x y) - A x y‖ ≤ Real.exp (-(Nat.cast (q17 (q22.run (q36.run i))) * (10 * w))))
            (@Transfer.tr_std q36.stage Type (MapPair d u)) q70 :); have q73 := (fun (q72 : ShelfModel.Sample) => q0 _ _ _ _ _ (q37 q72) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q71 q73) :) :);
            (Transfer.dischargeProof _ _ _ h _ q35 q75 :) :); (Transfer.discharge _ _ (opObj q5 (↥D.K) Gate) _ _ q21 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q78 :) :);
            (Transfer.discharge _ _ q16 _ _ q12 q80 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) q81 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q83 :)
          exact Transfer.doneClose _ _ q85); clear h; intro capture capture capture capture capture h)
      obtain ⟨s,r,-,s₁,r₁,F,hF,g⟩ := h v.embedding
      exact ⟨(s,r),F,s₁,r₁,hF,g⟩
    obtain ⟨s,rfl⟩ := MW.StdFinite.surj s
    refine ⟨s,A,?_,?_,?_,?_⟩
    · intro g; by_contra H; (suffices q0 : ∀ (capture : Type) (capture_1 : Fintype capture) (A : Matrix capture capture ℂ) (capture_2 : capture → ParamV.Grid u d) (capture_3 : Matrix capture capture ℂ)
                               (capture_4 : ℕ), ((∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val) (s.1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t))
                               (s.2 g).val ≤ R) ∧ Nat.cast (Matrix.rank A) ≤ ε * Nat.cast (Fintype.card capture) ∧ ∀ (x y : capture), ‖(if s.2 (capture_2 x) = s.1 (capture_2 y) then 0 else capture_3 x y) - A x y‖ ≤ Real.exp
                               (-(Nat.cast capture_4 * (10 * w)))) → False from (by
                                set_option backward.isDefEq.respectTransparency false in
                                let q4 := D.S
                                let q14 := HMatrix q4 q4 ℂ
                                let q22 := Arr q4 (fixed (ParamV.Grid u d))
                                let q23 := (ActDataV.script D).S
                                have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q54 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i)))
                                  (q7 : Rep q5.stage (I := FintObj q4) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _
                                  (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run i)) q8
                                  (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q9 :); have q53 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run
                                  (q11.run i))) (q2 (q5.run (q11.run i))) ℂ) (q13 : Rep q11.stage A q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q11.run i)))
                                  (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q16 := (@Transfer.tr_std q11.stage Type (ParamV.Grid u d) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                  (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) q15 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q52 := (fun
                                  (q19 : Reidx q11.stage) (q20 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q19.run i))) → ParamV.Grid u d) (q21 : Rep q19.stage F.point q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                  (GermKit.U.standard Type) _ q23 _ (fun i => q2 (q5.run (q11.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q19) :);
                                  have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q2 (q5.run (q11.run (q19.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q19) :);
                                  have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q25 :); have q50 := (fun (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q19.run
                                  (q27.run i))))) (q2 (q5.run (q11.run (q19.run (q27.run i))))) ℂ) (q29 : Rep q27.stage (wet (ActDataV.script D) F.raw v) q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => MapPair d u) (fixed
                                  (MapPair d u)) _ (std s) _ (fun i => s) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage (MapPair d u) s) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx
                                  (Rep.reidx q3 q5) q11) q19) q27 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q11.run (q19.run (q27.run i))))) q32 q33 :);
                                  have q35 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q4) _ idxFin _ (fun i => q6 (q11.run (q19.run (q27.run i)))) q34 (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q19) q27) :);
                                  have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q14 _ A _ (fun i => q12 (q19.run (q27.run i))) q35 (@Rep.reidx _ q14 _ A _ (@Rep.reidx _ q14 _ A q12 q13 q19) q27) :);
                                  have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ParamV.Grid u d) q22 _ F.point _ (fun i => q20 (q27.run i)) q36 (@Rep.reidx _ q22 _ F.point q20 q21 q27) :);
                                  have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℂ) q14 _ (wet (ActDataV.script D) F.raw v) _ q28 q37 q29 :); have q48 := (fun (q30 : ShelfModel.Sample → ℕ)
                                  (q31 : Rep q27.stage D.n q30) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q30 q38 q31 :); have q41 := (Transfer.Prog.tr_readProp _ (fun
                                  (ρ : (_ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ℂ) × (ρ.1.1.2 → ParamV.Grid u d)) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℂ) × ℕ) => @And
                                  (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val) (ρ.1.1.1.1.1.1.2.1 g).val ≤ R) (@And (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t))
                                  (ρ.1.1.1.1.1.1.2.2 g).val ≤ R) (@And (@LE.le ℝ _ (@Nat.cast ℝ _ (@Matrix.rank ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ℂ ρ.1.1.1.1.2 _ ρ.1.1.1.2)) (@HMul.hMul ℝ ℝ ℝ _ ε (@Nat.cast ℝ _
                                  (@Fintype.card ρ.1.1.1.1.1.2 ρ.1.1.1.1.2)))) (∀ (x y : ρ.1.1.1.1.1.2), ‖(if ρ.1.1.1.1.1.1.2.2 (ρ.1.1.2 x) = ρ.1.1.1.1.1.1.2.1 (ρ.1.1.2 y) then 0 else ρ.1.2 x y) - ρ.1.1.1.2 x y‖ ≤ Real.exp
                                  (-(Nat.cast ρ.2 * (10 * w))))))) _ _ q39 :); have q47 := (fun (q42 : Reidx q27.stage) (q43 : ∀ (i : ShelfModel.Sample), (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val)
                                  (s.1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) (s.2 g).val ≤ R) ∧ Nat.cast (Matrix.rank (q12 (q19.run (q27.run (q42.run i))))) ≤ ε * Nat.cast (Fintype.card
                                  (q2 (q5.run (q11.run (q19.run (q27.run (q42.run i))))))) ∧ ∀ (x y : q2 (q5.run (q11.run (q19.run (q27.run (q42.run i)))))), ‖(if s.2 (q20 (q27.run (q42.run i)) x) = s.1 (q20 (q27.run
                                  (q42.run i)) y) then 0 else q28 (q42.run i) x y) - q12 (q19.run (q27.run (q42.run i))) x y‖ ≤ Real.exp (-(Nat.cast (q30 (q42.run i)) * (10 * w)))) => have q45 := (fun (q44 : ShelfModel.Sample) =>
                                  q0 _ _ _ _ _ _ (q43 q44) :); have q46 := (Transfer.finish _ _ (@Transfer.tr_const q42.stage False) q45 :); (Transfer.doneBase q42.stage _ q46 :) :); (Transfer.dischargeProof _ _ _ hs _ q41 q47 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℕ) q48 :) :); (Transfer.discharge _ _ (HMatrix q23 q23 ℂ) _ _ q26 q50 :) :); (Transfer.discharge _ _ q22 _ _ q18 q52 :) :);
                                  (Transfer.discharge _ _ q14 _ _ q10 q53 :) :); (Transfer.discharge _ _ (FintObj q4) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2
                                  (@Transfer.Prog.models_empty q1) q3)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
                                exact Transfer.doneClose _ _ q58); clear A hs; intro capture capture A capture capture capture hs); exact H (hs.1 g)
    · intro g; by_contra H; (suffices q0 : ∀ (capture : Type) (capture_1 : Fintype capture) (A : Matrix capture capture ℂ) (capture_2 : capture → ParamV.Grid u d) (capture_3 : Matrix capture capture ℂ)
                               (capture_4 : ℕ), ((∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val) (s.1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t))
                               (s.2 g).val ≤ R) ∧ Nat.cast (Matrix.rank A) ≤ ε * Nat.cast (Fintype.card capture) ∧ ∀ (x y : capture), ‖(if s.2 (capture_2 x) = s.1 (capture_2 y) then 0 else capture_3 x y) - A x y‖ ≤ Real.exp
                               (-(Nat.cast capture_4 * (10 * w)))) → False from (by
                                set_option backward.isDefEq.respectTransparency false in
                                let q4 := D.S
                                let q14 := HMatrix q4 q4 ℂ
                                let q22 := Arr q4 (fixed (ParamV.Grid u d))
                                let q23 := (ActDataV.script D).S
                                have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q54 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i)))
                                  (q7 : Rep q5.stage (I := FintObj q4) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _
                                  (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run i)) q8
                                  (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q9 :); have q53 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run
                                  (q11.run i))) (q2 (q5.run (q11.run i))) ℂ) (q13 : Rep q11.stage A q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q11.run i)))
                                  (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q16 := (@Transfer.tr_std q11.stage Type (ParamV.Grid u d) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                  (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) q15 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q52 := (fun
                                  (q19 : Reidx q11.stage) (q20 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q19.run i))) → ParamV.Grid u d) (q21 : Rep q19.stage F.point q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                  (GermKit.U.standard Type) _ q23 _ (fun i => q2 (q5.run (q11.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q19) :);
                                  have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q2 (q5.run (q11.run (q19.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q19) :);
                                  have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q25 :); have q50 := (fun (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q19.run
                                  (q27.run i))))) (q2 (q5.run (q11.run (q19.run (q27.run i))))) ℂ) (q29 : Rep q27.stage (wet (ActDataV.script D) F.raw v) q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => MapPair d u) (fixed
                                  (MapPair d u)) _ (std s) _ (fun i => s) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage (MapPair d u) s) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx
                                  (Rep.reidx q3 q5) q11) q19) q27 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q11.run (q19.run (q27.run i))))) q32 q33 :);
                                  have q35 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q4) _ idxFin _ (fun i => q6 (q11.run (q19.run (q27.run i)))) q34 (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q19) q27) :);
                                  have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q14 _ A _ (fun i => q12 (q19.run (q27.run i))) q35 (@Rep.reidx _ q14 _ A _ (@Rep.reidx _ q14 _ A q12 q13 q19) q27) :);
                                  have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ParamV.Grid u d) q22 _ F.point _ (fun i => q20 (q27.run i)) q36 (@Rep.reidx _ q22 _ F.point q20 q21 q27) :);
                                  have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℂ) q14 _ (wet (ActDataV.script D) F.raw v) _ q28 q37 q29 :); have q48 := (fun (q30 : ShelfModel.Sample → ℕ)
                                  (q31 : Rep q27.stage D.n q30) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q30 q38 q31 :); have q41 := (Transfer.Prog.tr_readProp _ (fun
                                  (ρ : (_ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ℂ) × (ρ.1.1.2 → ParamV.Grid u d)) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℂ) × ℕ) => @And
                                  (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val) (ρ.1.1.1.1.1.1.2.1 g).val ≤ R) (@And (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t))
                                  (ρ.1.1.1.1.1.1.2.2 g).val ≤ R) (@And (@LE.le ℝ _ (@Nat.cast ℝ _ (@Matrix.rank ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ℂ ρ.1.1.1.1.2 _ ρ.1.1.1.2)) (@HMul.hMul ℝ ℝ ℝ _ ε (@Nat.cast ℝ _
                                  (@Fintype.card ρ.1.1.1.1.1.2 ρ.1.1.1.1.2)))) (∀ (x y : ρ.1.1.1.1.1.2), ‖(if ρ.1.1.1.1.1.1.2.2 (ρ.1.1.2 x) = ρ.1.1.1.1.1.1.2.1 (ρ.1.1.2 y) then 0 else ρ.1.2 x y) - ρ.1.1.1.2 x y‖ ≤ Real.exp
                                  (-(Nat.cast ρ.2 * (10 * w))))))) _ _ q39 :); have q47 := (fun (q42 : Reidx q27.stage) (q43 : ∀ (i : ShelfModel.Sample), (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val)
                                  (s.1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) (s.2 g).val ≤ R) ∧ Nat.cast (Matrix.rank (q12 (q19.run (q27.run (q42.run i))))) ≤ ε * Nat.cast (Fintype.card
                                  (q2 (q5.run (q11.run (q19.run (q27.run (q42.run i))))))) ∧ ∀ (x y : q2 (q5.run (q11.run (q19.run (q27.run (q42.run i)))))), ‖(if s.2 (q20 (q27.run (q42.run i)) x) = s.1 (q20 (q27.run
                                  (q42.run i)) y) then 0 else q28 (q42.run i) x y) - q12 (q19.run (q27.run (q42.run i))) x y‖ ≤ Real.exp (-(Nat.cast (q30 (q42.run i)) * (10 * w)))) => have q45 := (fun (q44 : ShelfModel.Sample) =>
                                  q0 _ _ _ _ _ _ (q43 q44) :); have q46 := (Transfer.finish _ _ (@Transfer.tr_const q42.stage False) q45 :); (Transfer.doneBase q42.stage _ q46 :) :); (Transfer.dischargeProof _ _ _ hs _ q41 q47 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℕ) q48 :) :); (Transfer.discharge _ _ (HMatrix q23 q23 ℂ) _ _ q26 q50 :) :); (Transfer.discharge _ _ q22 _ _ q18 q52 :) :);
                                  (Transfer.discharge _ _ q14 _ _ q10 q53 :) :); (Transfer.discharge _ _ (FintObj q4) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2
                                  (@Transfer.Prog.models_empty q1) q3)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
                                exact Transfer.doneClose _ _ q58); clear A hs; intro capture capture A capture capture capture hs); exact H (hs.2.1 g)
    · (suffices q0 : ∀ (capture : Type) (capture_1 : Fintype capture) (A : Matrix capture capture ℂ) (capture_2 : capture → ParamV.Grid u d) (capture_3 : Matrix capture capture ℂ) (capture_4 : ℕ), ((∀ (g : ParamV.Grid u d), dist
         (DFunLike.coe (ActDataV.lens D v) g.val) (s.1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) (s.2 g).val ≤ R) ∧ Nat.cast (Matrix.rank A) ≤ ε * Nat.cast
         (Fintype.card capture) ∧ ∀ (x y : capture), ‖(if s.2 (capture_2 x) = s.1 (capture_2 y) then 0 else capture_3 x y) - A x y‖ ≤ Real.exp (-(Nat.cast capture_4 * (10 * w)))) → Nat.cast (Matrix.rank A) ≤ ε * Nat.cast
         (Nat.card capture) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := GermKit.U.standard Type
          let q5 := D.S
          let q9 := FintObj q5
          let q16 := HMatrix q5 q5 ℂ
          let q24 := Arr q5 (fixed (ParamV.Grid u d))
          let q25 := (ActDataV.script D).S
          have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
          let q55 := hcard q5
          let q56 : (Hy ℝ) := hnatCast q55
          have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q75 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fintype (q2 (q6.run i))) (q8 : Rep q6.stage
            (I := q9) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q6.run i))) idxFin q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
            (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run i)) q10 (Rep.reidx q3 q6) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q11 :);
            have q74 := (fun (q13 : Reidx q6.stage) (q14 : (i : ShelfModel.Sample) → Matrix (q2 (q6.run (q13.run i))) (q2 (q6.run (q13.run i))) ℂ) (q15 : Rep q13.stage A q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q4 _ q5 _ (fun i => q2 (q6.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q6) q13) :); have q18 := (@Transfer.tr_std q13.stage Type (ParamV.Grid u d) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) q17 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q73 := (fun
            (q21 : Reidx q13.stage) (q22 : (i : ShelfModel.Sample) → q2 (q6.run (q13.run (q21.run i))) → ParamV.Grid u d) (q23 : Rep q21.stage F.point q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2
            (q6.run (q13.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q6.run (q13.run
            (q21.run i)))) q26 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q21) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q27 :); have q71 := (fun (q29 : Reidx q21.stage)
            (q30 : (i : ShelfModel.Sample) → Matrix (q2 (q6.run (q13.run (q21.run (q29.run i))))) (q2 (q6.run (q13.run (q21.run (q29.run i))))) ℂ) (q31 : Rep q29.stage (wet (ActDataV.script D) F.raw v) q30) =>
            have q34 := (Transfer.Prog.models_push _ (fun ρ => MapPair d u) (fixed (MapPair d u)) _ (std s) _ (fun i => s) (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage (MapPair d u) s) :); have q35 := (Rep.reidx
            (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q21) q29 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q13.run (q21.run (q29.run i))))) q34 q35 :);
            have q37 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) q9 _ idxFin _ (fun i => q7 (q13.run (q21.run (q29.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q8 q13) q21) q29) :); have q38 := (Transfer.Prog.models_push _
            (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q16 _ A _ (fun i => q14 (q21.run (q29.run i))) q37 (@Rep.reidx _ q16 _ A _ (@Rep.reidx _ q16 _ A q14 q15 q21) q29) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2 → ParamV.Grid u d) q24 _ F.point _ (fun i => q22 (q29.run i)) q38 (@Rep.reidx _ q24 _ F.point q22 q23 q29) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℂ) q16 _ (wet
            (ActDataV.script D) F.raw v) _ q30 q39 q31 :); have q69 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q29.stage D.n q32) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q32 q40 q33 :);
            have q43 := (Transfer.Prog.tr_readProp _ (fun
            (ρ : (_ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ℂ) × (ρ.1.1.2 → ParamV.Grid u d)) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℂ) × ℕ) => @And (∀ (g : ParamV.Grid u d), dist
            (DFunLike.coe (ActDataV.lens D v) g.val) (ρ.1.1.1.1.1.1.2.1 g).val ≤ R) (@And (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) (ρ.1.1.1.1.1.1.2.2 g).val ≤ R) (@And (@LE.le ℝ _ (@Nat.cast ℝ _
            (@Matrix.rank ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ℂ ρ.1.1.1.1.2 _ ρ.1.1.1.2)) (@HMul.hMul ℝ ℝ ℝ _ ε (@Nat.cast ℝ _ (@Fintype.card ρ.1.1.1.1.1.2 ρ.1.1.1.1.2)))) (∀ (x y : ρ.1.1.1.1.1.2), ‖(if ρ.1.1.1.1.1.1.2.2
            (ρ.1.1.2 x) = ρ.1.1.1.1.1.1.2.1 (ρ.1.1.2 y) then 0 else ρ.1.2 x y) - ρ.1.1.1.2 x y‖ ≤ Real.exp (-(Nat.cast ρ.2 * (10 * w))))))) _ _ q41 :); have q68 := (fun (q44 : Reidx q29.stage)
            (q45 : ∀ (i : ShelfModel.Sample), (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val) (s.1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t))
            (s.2 g).val ≤ R) ∧ Nat.cast (Matrix.rank (q14 (q21.run (q29.run (q44.run i))))) ≤ ε * Nat.cast (Fintype.card (q2 (q6.run (q13.run (q21.run (q29.run (q44.run i))))))) ∧ ∀ (x y : q2 (q6.run (q13.run (q21.run (q29.run
            (q44.run i)))))), ‖(if s.2 (q22 (q29.run (q44.run i)) x) = s.1 (q22 (q29.run (q44.run i)) y) then 0 else q30 (q44.run i) x y) - q14 (q21.run (q29.run (q44.run i))) x y‖ ≤ Real.exp (-(Nat.cast (q32 (q44.run i)) * (10 * w)))) =>
            have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q13.run (q21.run (q29.run (q44.run i)))))) (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ q4 _ _ _ q35 q44) :);
            have q47 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q13) q21) q29) q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) q9 _ idxFin _ (fun i => q7 (q13.run (q21.run (q29.run (q44.run i))))) q46 q47 :);
            have q49 := (Rep.reidx (@Rep.reidx _ q16 _ A _ (@Rep.reidx _ q16 _ A q14 q15 q21) q29) q44 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q16 _ A _ (fun i => q14 (q21.run (q29.run
            (q44.run i)))) q48 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@rk._proof_1 q5 D.idx A) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rk A) _ (fun i => Matrix.rank (q14 (q21.run (q29.run
            (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (rk A)) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
            (fixed ℝ) _ (hnatCast (rk A)) _ (fun i => Nat.cast (Matrix.rank (q14 (q21.run (q29.run (q44.run i)))))) (@Transfer.Prog.models_empty q44.stage) q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std ε) _
            (fun i => ε) (@Transfer.Prog.models_empty q44.stage) (@Transfer.tr_std q44.stage ℝ ε) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q5) _ q46 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q55 _ (fun i => Nat.card (q2 (q6.run (q13.run (q21.run (q29.run (q44.run i))))))) (@Transfer.Prog.models_empty q44.stage) q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℝ Real.instNatCast q55) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q56 _ (fun i => Nat.cast (Nat.card (q2 (q6.run (q13.run (q21.run (q29.run (q44.run i)))))))) q57 q60 :);
            have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (std ε) q56) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std ε * q56) _ (fun i => ε * Nat.cast (Nat.card (q2
            (q6.run (q13.run (q21.run (q29.run (q44.run i)))))))) q54 q62 :); have q64 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q63 :); have q66 := (fun (q65 : ShelfModel.Sample) => q0 _ _ _ _ _ _ (q45 q65) :);
            (Transfer.doneBase q44.stage _ (Transfer.finish _ _ q64 q66) :) :); (Transfer.dischargeProof _ _ _ hs _ q43 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29.stage Type ℕ) q69 :) :); (Transfer.discharge _ _
            (HMatrix q25 q25 ℂ) _ _ q28 q71 :) :); (Transfer.discharge _ _ q24 _ _ q20 q73 :) :); (Transfer.discharge _ _ q16 _ _ q12 q74 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q77 :)
          exact Transfer.doneClose _ _ q79); clear A hs; intro capture capture A capture capture capture hs)
      rw [Nat.card_eq_fintype_card]
      exact hs.2.2.1
    · (suffices q0 : ∀ (capture : Type), ∀ (x19 : Fintype capture), ∀ (x20 : Matrix capture capture ℂ), ∀ (x21 : capture → ParamV.Grid u d), ∀ (x22 : Matrix capture capture ℂ), ∀ (x23 : ℕ), (@And (∀ (g : ParamV.Grid u d), dist (DFunLike.coe
         (ActDataV.lens D v) g.val) (s.1 g).val ≤ R) (@And (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) (s.2 g).val ≤ R) (@And (Nat.cast (Matrix.rank x20) ≤ ε * Nat.cast (Fintype.card capture))
         (∀ (x : capture), ∀ (y : capture), @LE.le ℝ _ (‖(if s.2 (x21 x) = s.1 (x21 y) then 0 else x22 x y) - x20 x y‖) (@Real.exp (@Neg.neg ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast x23) (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 10)
         (@instOfNatAtLeastTwo ℝ (nat_lit 10) _ loc._proof_2)) w)))))))) → ∀ (i : capture), ∀ (j : capture), @LE.le ℝ _ (@norm ℂ _ (@HSub.hSub (Matrix capture capture ℂ) (Matrix capture capture ℂ) (Matrix capture capture ℂ) _ (@DFunLike.coe
         ((capture → capture → ℂ) ≃ Matrix capture capture ℂ) (capture → capture → ℂ) (fun x => Matrix capture capture ℂ) _ Matrix.of (fun (x27 : capture) => fun (x28 : capture) => @ite ℂ ((fun i j => s.2 i = s.1 j) (x21 x27) (x21 x28))
         (Classical.propDecidable ((fun i j => s.2 i = s.1 j) (x21 x27) (x21 x28))) 0 (x22 x27 x28))) x20 i j)) (Real.exp (Nat.cast x23 * -(10 * w))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := D.S
          let q8 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Matrix ρ.1.2 ρ.2 ℂ
          let q13 := HMatrix q4 q4 ℂ
          let q21 := Arr q4 (fixed (ParamV.Grid u d))
          let q26 := wet (ActDataV.script D) F.raw v
          let q29 := D.n
          let q34 := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × MapPair d u) × Type) × Fintype ρ.2) => Matrix ρ.1.2 ρ.1.2 ℂ
          let q37 := fun (ρ : (ρ : Sigma q34) × (ρ.1.1.2 → ParamV.Grid u d)) => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℂ
          let q43 := blocked F.point (fun i j => s.2 i = s.1 j) q26
          have q44 := @HMatrix.instSubEl._proof_1 q4 q4 ℂ Complex.instSub q43 A
          have q45 := @blocked._proof_1 (ParamV.Grid u d) q4 F.point (fun i j => s.2 i = s.1 j) q26
          let q54 := q43 - A
          let q56 : (Hy ℝ) := hnatCast q29
          have q57 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
          let q58 := -(10 * w)
          let q59 := std q58
          let q65 := q56 * q59
          have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q78 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
            (I := FintObj q4) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q9 := (Transfer.Prog.rep_readType _ q8 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q5)) (@Rep.reidx q1 _ _ _ q2 q3 q5)) :); have q77 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run
            (q10.run i))) (q2 (q5.run (q10.run i))) ℂ) (q12 : Rep q10.stage A q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q10.run i)))
            (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q15 := (@Transfer.tr_std q10.stage Type (ParamV.Grid u d) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) q14 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q76 := (fun (q18 : Reidx q10.stage)
            (q19 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q18.run i))) → ParamV.Grid u d) (q20 : Rep q18.stage F.point q19) => have q22 := (Transfer.Prog.rep_readType _ q8 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q5) q10) q18)) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q5) q10) q18)) :);
            have q74 := (fun (q23 : Reidx q18.stage) (q24 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q10.run (q18.run (q23.run i))))) (q2 (q5.run (q10.run (q18.run (q23.run i))))) ℂ) (q25 : Rep q23.stage q26 q24) =>
            have q30 := (Transfer.Prog.models_push _ (fun ρ => MapPair d u) (fixed (MapPair d u)) _ (std s) _ (fun i => s) (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage (MapPair d u) s) :); have q31 := (Rep.reidx
            (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q18) q23 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q10.run (q18.run (q23.run i))))) q30 q31 :);
            have q33 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q4) _ idxFin _ (fun i => q6 (q10.run (q18.run (q23.run i)))) q32 (Rep.reidx (Rep.reidx (Rep.reidx q7 q10) q18) q23) :);
            have q35 := (Transfer.Prog.models_push _ q34 q13 _ A _ (fun i => q11 (q18.run (q23.run i))) q33 (@Rep.reidx _ q13 _ A _ (@Rep.reidx _ q13 _ A q11 q12 q18) q23) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2 → ParamV.Grid u d) q21 _ F.point _ (fun i => q19 (q23.run i)) q35 (@Rep.reidx _ q21 _ F.point q19 q20 q23) :); have q38 := (Transfer.Prog.models_push _ q37 q13 _ q26 _ q24 q36 q25 :); have q72 := (fun
            (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q23.stage q29 q27) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ q27 q38 q28 :); have q40 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : Sigma q37) × ℕ) =>
            @And (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val) (ρ.1.1.1.1.1.1.2.1 g).val ≤ R) (@And (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) (ρ.1.1.1.1.1.1.2.2 g).val ≤ R) (@And
            (@LE.le ℝ _ (@Nat.cast ℝ _ (@Matrix.rank ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ℂ ρ.1.1.1.1.2 _ ρ.1.1.1.2)) (@HMul.hMul ℝ ℝ ℝ _ ε (@Nat.cast ℝ _ (@Fintype.card ρ.1.1.1.1.1.2 ρ.1.1.1.1.2)))) (∀ (x y : ρ.1.1.1.1.1.2), ‖(if ρ.1.1.1.1.1.1.2.2
            (ρ.1.1.2 x) = ρ.1.1.1.1.1.1.2.1 (ρ.1.1.2 y) then 0 else ρ.1.2 x y) - ρ.1.1.1.2 x y‖ ≤ Real.exp (-(Nat.cast ρ.2 * (10 * w))))))) _ _ q39 :);
            have q71 : (∀ (q41 : Reidx q23.stage), (∀ (i : ShelfModel.Sample), (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) g.val) (s.1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v)
              (g.val + t)) (s.2 g).val ≤ R) ∧ Nat.cast (Matrix.rank (q11 (q18.run (q23.run (q41.run i))))) ≤ ε * Nat.cast (Fintype.card (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i))))))) ∧ ∀ (x y : q2 (q5.run (q10.run (q18.run
              (q23.run (q41.run i)))))), ‖(if s.2 (q19 (q23.run (q41.run i)) x) = s.1 (q19 (q23.run (q41.run i)) y) then 0 else q24 (q41.run i) x y) - q11 (q18.run (q23.run (q41.run i))) x y‖ ≤ Real.exp (-(Nat.cast (q27
              (q41.run i)) * (10 * w)))) → Transfer.Need q41.stage ShelfModel.Stage.first (Lip q54 q65)) := (fun (q41 : Reidx q23.stage) (q42 : ∀ (i : ShelfModel.Sample), (∀ (g : ParamV.Grid u d), dist (DFunLike.coe
            (ActDataV.lens D v) g.val) (s.1 g).val ≤ R) ∧ (∀ (g : ParamV.Grid u d), dist (DFunLike.coe (ActDataV.lens D v) (g.val + t)) (s.2 g).val ≤ R) ∧ Nat.cast (Matrix.rank (q11 (q18.run (q23.run (q41.run i))))) ≤ ε * Nat.cast
            (Fintype.card (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i))))))) ∧ ∀ (x y : q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))), ‖(if s.2 (q19 (q23.run (q41.run i)) x) = s.1 (q19 (q23.run (q41.run i)) y) then 0 else q24
            (q41.run i) x y) - q11 (q18.run (q23.run (q41.run i))) x y‖ ≤ Real.exp (-(Nat.cast (q27 (q41.run i)) * (10 * w)))) => let q46 := (fun i => q2 (q5.run (q10.run (q18.run (q23.run (q41.run i))))) :);
            have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q46 (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ _ _ q31 q41) :); have q48 := (Rep.reidx
            (@Rep.reidx _ q21 _ F.point q19 q20 q23) q41 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ParamV.Grid u d) q21 _ F.point _ (fun i => q19 (q23.run (q41.run i))) q47 q48 :); have q50 := (Transfer.Prog.models_push _
            (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) q13 _ q26 _ (fun i => q24 (q41.run i)) q49 (Rep.reidx q25 q41) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q46 q47
            (@Rep.reidx _ _ _ _ _ q31 q41) :); have q52 := (@Transfer.Prog.models_push q41.stage ((_ : (_ : PUnit.{1}) × Type) × Type) q8 q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q43 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))⟩, q2 (q5.run (q10.run (q18.run (q23.run
            (q41.run i)))))⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe ((q2 (q5.run (q10.run (q18.run (q23.run (q41.run i))))) → q2 (q5.run (q10.run (q18.run (q23.run (q41.run i))))) → ℂ) ≃ Matrix (q2 (q5.run (q10.run (q18.run (q23.run
            (q41.run i)))))) (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) ℂ) (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i))))) → q2 (q5.run (q10.run (q18.run (q23.run (q41.run i))))) → ℂ) (fun x => Matrix (q2 (q5.run
            (q10.run (q18.run (q23.run (q41.run i)))))) (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) ℂ) _ Matrix.of (fun (x70 : q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) => fun (j : q2 (q5.run (q10.run (q18.run
            (q23.run (q41.run i)))))) => @ite ℂ (s.2 (q19 (q23.run (q41.run i)) x70) = s.1 (q19 (q23.run (q41.run i)) j)) (Classical.propDecidable (s.2 (q19 (q23.run (q41.run i)) x70) = s.1 (q19 (q23.run (q41.run i)) j))) 0 (q24
            (q41.run i) x70 j))) q51 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q50) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ℂ) q13 _ A _ (fun i => q11 (q18.run (q23.run (q41.run i)))) q52
            (@Rep.reidx _ q13 _ A _ (@Rep.reidx _ q13 _ A _ (@Rep.reidx _ q13 _ A q11 q12 q18) q23) q41) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) q13 _ q54 _ (fun (i : ShelfModel.Sample) => @HSub.hSub (Matrix
            (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) ℂ) (Matrix (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) (q2 (q5.run (q10.run (q18.run (q23.run
            (q41.run i)))))) ℂ) (Matrix (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) ℂ) _ (@DFunLike.coe ((q2 (q5.run (q10.run (q18.run (q23.run (q41.run i))))) → q2 (q5.run
            (q10.run (q18.run (q23.run (q41.run i))))) → ℂ) ≃ Matrix (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) ℂ) (q2 (q5.run (q10.run (q18.run (q23.run
            (q41.run i))))) → q2 (q5.run (q10.run (q18.run (q23.run (q41.run i))))) → ℂ) (fun x => Matrix (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) (q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) ℂ) _ Matrix.of (fun
            (x74 : q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) => fun (j : q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) => @ite ℂ (s.2 (q19 (q23.run (q41.run i)) x74) = s.1 (q19 (q23.run (q41.run i)) j))
            (Classical.propDecidable (s.2 (q19 (q23.run (q41.run i)) x74) = s.1 (q19 (q23.run (q41.run i)) j))) 0 (q24 (q41.run i) x74 j))) (q11 (q18.run (q23.run (q41.run i))))) q47 (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q53) :);
            have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => q27 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q28 q41) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℝ Real.instNatCast q29) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q56 _ (fun i => Nat.cast (q27 (q41.run i))) (@Transfer.Prog.models_empty q41.stage) q61 :);
            have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q59 _ (fun i => q58) q62 (@Transfer.tr_std q41.stage ℝ q58) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instMulHy._proof_1 ℝ Real.instMul q56 q59) _ q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q65 _ (fun i => Nat.cast (q27 (q41.run i)) * q58) q55 q64 :); have q67 := (Transfer.Prog.tr_readProp _
            (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q66 :); have q69 := (fun (q68 : ShelfModel.Sample) => q0 _ _ _ _ _ _ (q42 q68) :); (Transfer.doneBase q41.stage _ (Transfer.finish (Lip q54 q65) _ q67 q69) :) :);
            (Transfer.dischargeProof _ _ _ hs _ q40 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℕ) q72 :) :); (Transfer.discharge _ _ (HMatrix (ActDataV.script D).S
            (ActDataV.script D).S ℂ) _ _ q22 q74 :) :); (Transfer.discharge _ _ q21 _ _ q17 q76 :) :); (Transfer.discharge _ _ q13 _ _ q9 q77 :) :); (Transfer.discharge _ _ (FintObj q4) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q80 :)
          exact Transfer.doneClose _ _ q82); clear A hs; intro capture capture A capture capture capture hs)
      intro x y
      simp only [mul_neg,Matrix.sub_apply,Matrix.of_apply]
      split_ifs with e <;> simpa only [e,↓reduceIte] using hs.2.2.2 x y

  choose s A hs hr ht he using aux
  refine ⟨fun v => (s v).1,fun v => (s v).2,fun v g => by simpa using hs v g,hr,A,ht,?_⟩
  exact Rate.mono (c := -(10*w)) (fun v => ⟨_,he v,Paint.st_std D.script _⟩) (by linarith)

variable [NeZero d] {j k : ℕˢ} (J : ArchKitV D.arena)

lemma localized_tor {a : ℝ} (h : LocFitsV u w d a R)
    (p : HP D.S (HCoordV u d j)) (hd : d ∣ u.D) (hj : Sized D.n j a) (t : u.Γ) :
    Localized (tor J p t) (D.arena.iso t) w (torFluxV u) R := by
  apply localized h.2.1
  unfold tor
  simp only [ArchKitV.torOp, Op.inflate_ofMatrix, Op.matrix_ofMatrix]
  have hl := hj.lower
  have hp := hj.dyadic_atTop (J.tor_good d hd h.1)
  have ne := (inferInstance : Nonempty D.S)
  (suffices q0 : ∀ (capture : ℕ) {j : ℕ}, Nat.cast capture * a ≤ Nat.cast j → (∀ (t : ParamV.Γ u), TorGoodV D.arena d j t (J.tor d j t)) → ∀ (capture_1 : Type), Nonempty capture_1 → ∀ (capture_2 : Fintype capture_1) (p : Port capture_1
     (ParamV.Grid u d × Fin (j ^ (u.dim + 1)) × Fin j)), LocalizesV D.arena (fun i => (p.get i).1) (DFunLike.coe D.arena.iso t).val (torFluxV u) (Nat.cast capture * (10 * w)) R (Port.infM p (J.tor d j t)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := D.n
      let q7 : (Hy ℝ) := hnatCast q4
      have q22 := @ActDataV.nf u D
      have q23 := @ActDataV.gal u D
      let q26 := GermKit.U.standard Type
      let q27 := D.S
      let q33 := FintObj q27
      have q37 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) j
      let q40 := j ^ (u.dim + 1)
      let q48 := HCoordV u d j
      let q54 := HP q27 q48
      let q61 := Arr q27 (fixed (ParamV.Grid u d))
      let q62 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) q33 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q26 Transfer.Prog.empty q27) idxFin
      let q66 := HMatrix q48 q48 ↥D.K
      have q67 := @ArchKitV.torOp._proof_1 u _ q22 q23 D.arena J d j t
      let q68 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u d ρ.2) (CoordV u d ρ.2) ↥D.K) (fun ρ => J.tor d ρ.2 t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) q66 q67
      have q69 := @hpInflate._proof_1 q27 q48 ↥D.K instMulZeroClassOfSemiring.toZero p q68
      let q82 := hpInflate p q68
      have q84 := @AddCommMagma.to_isCommutative ℝ Real.instAddCommSemigroup.toAddCommMagma
      have q85 := @AddSubgroup.normal_of_isAddCommutative _ _ q84 (AddSubgroup.zmultiples 1)
      have q86 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q106 := fun (q1 : ShelfModel.Stage) => have q104 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std a) _ (fun i => a) q10 (@Transfer.tr_std q1 ℝ a) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q7 (std a)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q7 * std a) _ (fun i => Nat.cast (q2 i) * a) (@Transfer.Prog.models_empty q1) q12 :); have q102 := (fun
        (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 j q5) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast j) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast j) _ (fun i => Nat.cast (q5 i)) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q16 :); have q101 := (fun (q18 : Reidx q1) (q19 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q18.run i)) * a ≤ Nat.cast (q5 (q18.run i))) => have q99 := (fun (q20 : Reidx q18.stage) (q21 : ∀ (i : ShelfModel.Sample)
        (t : ParamV.Γ u), TorGoodV D.arena d (q5 (q18.run (q20.run i))) t (J.tor d (q5 (q18.run (q20.run i))) t)) => have q97 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q20.stage q27 q24) => have q95 := (fun (q28 : Reidx q20.stage)
        (q29 : ∀ (i : ShelfModel.Sample), Nonempty (q24 (q28.run i))) => have q93 := (fun (q30 : Reidx q28.stage) (q31 : (i : ShelfModel.Sample) → Fintype (q24 (q28.run (q30.run i)))) (q32 : Rep q30.stage (I := q33) (α := fun
        (i : ShelfModel.Sample) => Fintype (q24 (q28.run (q30.run i)))) idxFin q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => q24 (q28.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage)
        (Rep.reidx (Rep.reidx q25 q28) q30) :); have q35 := (@Transfer.tr_std q30.stage Type (ParamV.Grid u d) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d)
        (@Transfer.Prog.models_empty q30.stage) q35 :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q18) q20) q28) q30 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q5 (q18.run (q20.run
        (q28.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q40 _ (fun i => q5 (q18.run (q20.run (q28.run (q30.run i)))) ^ (u.dim + 1))
        (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q39) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _
        (HFin q40) _ (fun i => Fin (q5 (q18.run (q20.run (q28.run (q30.run i)))) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q30.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (HFin j) _ (fun i => Fin (q5
        (q18.run (q20.run (q28.run (q30.run i)))))) q43 (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ (HPadV u.dim j) _ (fun i => Fin (q5 (q18.run (q20.run (q28.run (q30.run i)))) ^ (u.dim + 1)) × Fin (q5 (q18.run (q20.run (q28.run (q30.run i)))))) q36 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q48 _ (fun i => ParamV.Grid u d × Fin (q5 (q18.run (q20.run (q28.run (q30.run i)))) ^ (u.dim + 1)) × Fin (q5 (q18.run (q20.run (q28.run
        (q30.run i)))))) q34 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q49 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q20) q28) q30 :); have q92 := (fun (q51 : Reidx q30.stage)
        (q52 : (i : ShelfModel.Sample) → Port (q24 (q28.run (q30.run (q51.run i)))) (ParamV.Grid u d × Fin (q5 (q18.run (q20.run (q28.run (q30.run (q51.run i))))) ^ (u.dim + 1)) × Fin (q5 (q18.run (q20.run (q28.run (q30.run
        (q51.run i)))))))) (q53 : Rep q51.stage p q52) => have q55 := (Rep.reidx (Rep.reidx (Rep.reidx q25 q28) q30) q51 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => q24 (q28.run (q30.run (q51.run i))))
        (@Transfer.Prog.models_empty q51.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q5 (q18.run (q20.run (q28.run (q30.run (q51.run i)))))) q56 (@Rep.reidx _ _ _ j _ q38 q51) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (ParamV.Grid u d × Fin (ρ.2 ^ (u.dim + 1)) × Fin ρ.2)) q54 _ p _ q52 q57 q53 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@readPoint._proof_1 u d j q27 p) _ q58 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) q33 _ idxFin _ (fun i => q31 (q51.run i)) q56 (Rep.reidx q32 q51) :); have q63 := (@Transfer.Prog.models_push q51.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2)
        (fun ρ => ρ.1.2 → ParamV.Grid u d) q61 q62 (readPoint p) (fun i => ⟨⟨PUnit.unit, q24 (q28.run (q30.run (q51.run i)))⟩, q31 (q51.run i)⟩) (fun i i_1 => ((q52 i).get i_1).1) q60 q59 :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q18.run (q20.run (q28.run (q30.run (q51.run i)))))) q63 (Rep.reidx q64 q51) :); have q70 := (@Transfer.tr_std q51.stage Type (ParamV.Grid u d) :); have q71 := (Transfer.Prog.models_push _
        (fun ρ => Type) q26 _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) (@Transfer.Prog.models_empty q51.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q40 _ (fun i => q5 (q18.run (q20.run
        (q28.run (q30.run (q51.run i))))) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q51.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q37 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q51.stage)
        (@Rep.reidx _ _ _ j _ q38 q51))) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (HFin q40) _ (fun i => Fin (q5 (q18.run (q20.run (q28.run
        (q30.run (q51.run i))))) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q51.stage) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (HFin j) _ (fun i => Fin (q5 (q18.run (q20.run (q28.run (q30.run
        (q51.run i))))))) q74 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ _ _ j _ q38 q51))) :);
        have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (HPadV u.dim j) _ (fun i => Fin (q5 (q18.run (q20.run (q28.run (q30.run
        (q51.run i))))) ^ (u.dim + 1)) × Fin (q5 (q18.run (q20.run (q28.run (q30.run (q51.run i))))))) q71 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _
        (fun ρ => Type) q26 _ q48 _ (fun i => ParamV.Grid u d × Fin (q5 (q18.run (q20.run (q28.run (q30.run (q51.run i))))) ^ (u.dim + 1)) × Fin (q5 (q18.run (q20.run (q28.run (q30.run (q51.run i))))))) q56 q78 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q54 _ p _ q52 q79 q53 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥D.K) q66 _ q68 _ (fun i => J.tor d (q5 (q18.run (q20.run (q28.run
        (q30.run (q51.run i)))))) t) q80 (@Transfer.Prog.rep_read _ _ _ _ _ q66 q67 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ _ _ j _ q38 q51))) :);
        have q83 := (@Transfer.Prog.models_push q51.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → ParamV.Grid u d)) × ℕ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (HMatrix q27 q27 ↥D.K) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → ParamV.Grid u d)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => ρ.1.2 → ParamV.Grid u d) q61 q62 (readPoint p)) q4) q82
        (fun i => ⟨⟨⟨⟨PUnit.unit, q24 (q28.run (q30.run (q51.run i)))⟩, q31 (q51.run i)⟩, fun i_1 => ((q52 i).get i_1).1⟩, q2 (q18.run (q20.run (q28.run (q30.run (q51.run i)))))⟩) (fun i => Port.infM (q52 i) (J.tor d (q5 (q18.run (q20.run
        (q28.run (q30.run (q51.run i)))))) t)) q65 (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q81) :); have q87 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → ParamV.Grid u d)) × ℕ) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) => @LocalizesV u D.K _ _ D.arena d ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ((DFunLike.coe D.arena.iso t).val)
        (torFluxV u) (Nat.cast ρ.1.2 * (10 * w)) R ρ.2) _ _ q83 :); have q90 := (fun (q88 : ShelfModel.Sample) => q0 _ (q19 (q20.run (q28.run (q30.run (q51.run q88))))) (q21 (q28.run (q30.run (q51.run q88)))) _ (q29 (q30.run (q51.run q88)))
        (q31 (q51.run q88)) (q52 q88) :); have q91 := (Transfer.finish (loc (readPoint p) (DFunLike.coe D.arena.iso t).val w (torFluxV u) R q82 q4 D.arena) _ q87 q90 :); (Transfer.doneBase q51.stage _ q91 :) :);
        (Transfer.discharge _ _ q54 _ _ q50 q92 :) :); (Transfer.discharge _ _ q33 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q26 _ q27 _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q26 _ _ q24 q25 q28))) q93 :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty _ _ q25) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage (Type 1) Type) q97 :) :);
        (Transfer.dischargeProof _ _ _ hp _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ j q5 q6 q18))) q99 :) :);
        (Transfer.dischargeProof _ _ _ hl _ q17 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q104 :)
      exact Transfer.doneClose _ _ q106); clear j localized_tor p hj hl hp ne; intro capture j hl hp capture ne capture p)
  refine ((hp t).loc.weaken ?_ h.2.2.1).inflate p
  have hL := u.L_pos
  apply le_trans (mul_le_mul_of_nonneg_left h.2.2.2 (by positivity))
  rw [← mul_assoc]
  gcongr

set_option maxHeartbeats 4000000 in
lemma localized_formal {s : ℝ} (hs : 0 < s)
    (p : HP D.S (HCoordV u d j ×ᵢ HFin k)) (hd : d = u.D)
    (hj : Sized D.n j (s * u.P^Param.C / (u.D:ℝ)^2))
    (hk : Sized D.n k (s*u.L^2)) (axis : Fin u.dim) :
    Localized (formal J p axis) 0 (widthV u s) (fluxV u) (radiusV u) := by
  subst d
  apply localized (by (set_option backward.isDefEq.respectTransparency false in
                       let q3 := (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u.base))) ^ 2000
                       have q8 := fun (q2 : q3 * s < 0) (q4 : 0 ≤ q3) => have q7 := (fun (q5 : 0 ≤ s) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q4 q5) q2 :); (HeckeWeil.Money.refuteLe _ _ q7 :)
                       have q9 := HeckeWeil.Money.Translate.rpowN (ParamV.L u) 2000
                       have q10 := HeckeWeil.Money.NormLemma.rr (Real.log (Nat.cast (Param.r u.base)))
                       have q11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q10 (HeckeWeil.Money.NormLemma.qp_nat 99)
                       have q12 := HeckeWeil.Money.NormLemma.ticomm (Real.log (Nat.cast (Param.r u.base))) (HeckeWeil.Money.NormLemma.qp 99 0)
                       have q13 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                       have q14 := HeckeWeil.Money.NormLemma.tr _ _ _ q13 (@HeckeWeil.Money.NormLemma.rpnat _ 1999)
                       have q15 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Real.log (Nat.cast (Param.r u.base)) * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ q9 q14
                       have q16 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q15
                       have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ q16 (HeckeWeil.Money.NormLemma.ticomm s q3)
                       have q18 := HeckeWeil.Money.Translate.r_le _ (widthV u s) _ _ (HeckeWeil.Money.NormLemma.rr 0) q17
                       have q22 := fun (q1 : ¬0 ≤ widthV u s) => have q19 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q18 q1) :); have q20 := (HeckeWeil.Money.protectCut _ q8 q19
                         (@HeckeWeil.Money.DB.evenNN _ 1000) :); (HeckeWeil.Money.badPair _ _ q20 (HeckeWeil.Money.relax _ _ hs) :)
                       exact Classical.byContradiction q22))
  unfold formal
  simp only [ArchKitV.formalOp, Op.inflate_ofMatrix, Op.matrix_ofMatrix]
  have hl := hj.lower
  have ht := hk.upper
  have hp := hj.dyadic_atTop J.formal_good
  have ne := (inferInstance : Nonempty D.S)
  (suffices q0 : ∀ (capture : ℕ) {j : ℕ}, Nat.cast capture * (s * ParamV.P u ^ Param.C / Nat.cast (ParamV.D u) ^ 2) ≤ Nat.cast j → ∀ {k : ℕ}, Nat.cast k ≤ Nat.cast 2 * (Nat.cast capture * (s * ParamV.L u ^ 2)) → (∀ (k : ℕ)
     (axis : Fin u.dim), FormalGoodV D.arena (ParamV.D u) j k (J.formal (ParamV.D u) j k axis)) → ∀ (capture_1 : Type), Nonempty capture_1 → ∀ (capture_2 : Fintype capture_1) (p : Port capture_1 ((ParamV.Grid u (ParamV.D u) × Fin
     (j ^ (u.dim + 1)) × Fin j) × Fin k)), LocalizesV D.arena (fun i => ((Port.sub p Port.fst).get i).1) 0 (fluxV u) (Nat.cast capture * (10 * widthV u s)) (radiusV u) (Port.infM p (J.formal (ParamV.D u) j k axis)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 : (Hy ℝ) := hnatCast q4
      let q8 := std (s * ParamV.P u ^ Param.C / Nat.cast (ParamV.D u) ^ 2)
      let q11 := fixed ℝ
      have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q28 := std (s * ParamV.L u ^ 2)
      let q29 := q7 * q28
      have q42 := @ActDataV.nf u D
      have q43 := @ActDataV.gal u D
      have q44 := ParamV.instNeZeroNatD u
      let q50 := GermKit.U.standard Type
      let q51 := D.S
      let q59 := fixed (ParamV.Grid u (ParamV.D u))
      have q61 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) j
      let q63 := j ^ (u.dim + 1)
      let q71 := HCoordV u (ParamV.D u) j
      let q78 := ProdObj q71 (HFin k)
      let q84 := HP q51 q78
      have q85 := @readPoint._proof_1 u (ParamV.D u) j q51 (hpSub p hpFst)
      let q113 := HMatrix q78 q78 ↥D.K
      have q114 := @ArchKitV.formalOp._proof_1 u _ q42 q43 D.arena J (ParamV.D u) j k axis
      let q115 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.D u) ρ.1.2 × Fin ρ.2) (CoordV u (ParamV.D u) ρ.1.2 × Fin ρ.2) ↥D.K) (fun ρ => J.formal (ParamV.D u) ρ.1.2 ρ.2 axis) (Transfer.Prog.push
        ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) q113 q114
      have q116 := @hpInflate._proof_1 q51 q78 ↥D.K instMulZeroClassOfSemiring.toZero p q115
      let q120 := hpInflate p q115
      have q122 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q145 := fun (q1 : ShelfModel.Stage) => have q143 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q7 _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q10 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q8 _ (fun i => s * ParamV.P u ^ Param.C / Nat.cast (ParamV.D u) ^ 2) q12 (@Transfer.tr_std q1 ℝ _) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q7 q8) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (q7 * q8) _ (fun i => Nat.cast (q2 i) * (s * ParamV.P u ^ Param.C / Nat.cast (ParamV.D u) ^ 2))
        (@Transfer.Prog.models_empty q1) q14 :); have q141 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 j q5) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q5 (@Transfer.Prog.models_empty q1) q6 :);
        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast j) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hnatCast j) _ (fun i => Nat.cast (q5 i)) q15 q17 :);
        have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q140 := (fun (q20 : Reidx q1) (q21 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q20.run i)) * (s * ParamV.P u ^ Param.C / Nat.cast
        (ParamV.D u) ^ 2) ≤ Nat.cast (q5 (q20.run i))) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage ℝ (Nat.cast 2)) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q7 _ (fun i => Nat.cast (q2 (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q11 (@hnatCast._proof_1 ℝ Real.instNatCast q4) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx q1 _ _ _ q2 q3 q20))) :); have q32 := (@Transfer.tr_std q20.stage ℝ (s * ParamV.L u ^ 2) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q28 _ (fun i => s * ParamV.L u ^ 2) q31 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q7 q28) _ q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q29 _ (fun i => Nat.cast (q2 (q20.run i)) * (s * ParamV.L u ^ 2)) q30 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 2 q29) _ q35 :); have q138 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q20.stage k q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q22
        (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hnatCast k) _ (fun i =>
        Nat.cast (q22 i)) (@Transfer.Prog.models_empty q20.stage) q25 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (2 * q29) _ (fun i => Nat.cast 2 * (Nat.cast (q2 (q20.run i)) * (s * ParamV.L u ^ 2))) q26 q36 :);
        have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q137 := (fun (q39 : Reidx q20.stage) (q40 : ∀ (i : ShelfModel.Sample), Nat.cast (q22 (q39.run i)) ≤ Nat.cast 2 * (Nat.cast (q2 (q20.run
        (q39.run i))) * (s * ParamV.L u ^ 2))) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q5 (q20.run (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q6 q20) q39) :);
        have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (k : ℕ) (axis : Fin u.dim), FormalGoodV D.arena (ParamV.D u) ρ.2 k (J.formal (ParamV.D u) ρ.2 k axis)) _ _ q41 :); have q136 := (fun (q46 : Reidx q39.stage)
        (q47 : ∀ (i : ShelfModel.Sample) (k : ℕ) (axis : Fin u.dim), FormalGoodV D.arena (ParamV.D u) (q5 (q20.run (q39.run (q46.run i)))) k (J.formal (ParamV.D u) (q5 (q20.run (q39.run (q46.run i)))) k axis)) => have q134 := (fun
        (q48 : ShelfModel.Sample → Type) (q49 : Rep q46.stage q51 q48) => have q132 := (fun (q52 : Reidx q46.stage) (q53 : ∀ (i : ShelfModel.Sample), Nonempty (q48 (q52.run i))) => have q73 := (Rep.reidx (Rep.reidx
        (Rep.reidx q23 q39) q46) q52 :); have q111 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q20) q39) q46) q52 :); have q130 := (fun (q54 : Reidx q52.stage) (q55 : (i : ShelfModel.Sample) → Fintype (q48 (q52.run (q54.run i))))
        (q56 : Rep q54.stage (I := FintObj q51) (α := fun (i : ShelfModel.Sample) => Fintype (q48 (q52.run (q54.run i)))) idxFin q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ q51 _ (fun i => q48 (q52.run
        (q54.run i))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx q49 q52) q54) :); have q58 := (@Transfer.tr_std q54.stage Type (ParamV.Grid u (ParamV.D u)) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q50 _ q59 _ (fun i => ParamV.Grid u (ParamV.D u)) (@Transfer.Prog.models_empty q54.stage) q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q5 (q20.run (q39.run (q46.run (q52.run
        (q54.run i)))))) (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (Rep.reidx (Rep.reidx q6 q20) q39) q46) q52) q54) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q63 _ (fun i => q5 (q20.run (q39.run (q46.run (q52.run (q54.run i))))) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q54.stage) (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q62) :); have q65 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ (HFin q63) _ (fun i => Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run i))))) ^ (u.dim + 1)))
        (@Transfer.Prog.models_empty q54.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ (HFin j) _ (fun i => Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run i))))))) q66
        (@Transfer.Prog.rep_readType _ _ _ _ _ q62) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ (HPadV u.dim j) _ (fun i => Fin (q5 (q20.run
        (q39.run (q46.run (q52.run (q54.run i))))) ^ (u.dim + 1)) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run i))))))) q60 q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q69 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ q71 _ (fun i => ParamV.Grid u (ParamV.D u) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run i))))) ^ (u.dim + 1)) × Fin (q5 (q20.run (q39.run (q46.run (q52.run
        (q54.run i))))))) (@Transfer.Prog.models_empty q54.stage) q70 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q22 (q39.run (q46.run (q52.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage)
        (Rep.reidx q73 q54) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ (HFin k) _ (fun i => Fin (q22 (q39.run (q46.run (q52.run
        (q54.run i)))))) q72 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q76 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ q78 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q5 (q20.run
        (q39.run (q46.run (q52.run (q54.run i))))) ^ (u.dim + 1)) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run i))))))) × Fin (q22 (q39.run (q46.run (q52.run (q54.run i)))))) q57 q77 :); have q80 := (Transfer.Prog.rep_readType _
        (fun ρ => Port ρ.1.2 ρ.2) _ _ q79 :); have q129 := (fun (q81 : Reidx q54.stage) (q82 : (i : ShelfModel.Sample) → Port (q48 (q52.run (q54.run (q81.run i)))) ((ParamV.Grid u (ParamV.D u) × Fin (q5 (q20.run (q39.run (q46.run (q52.run
        (q54.run (q81.run i)))))) ^ (u.dim + 1)) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i)))))))) × Fin (q22 (q39.run (q46.run (q52.run (q54.run (q81.run i)))))))) (q83 : Rep q81.stage p q82) =>
        have q86 := (Rep.reidx (Rep.reidx (Rep.reidx q49 q52) q54) q81 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ q51 _ (fun i => q48 (q52.run (q54.run (q81.run i)))) (@Transfer.Prog.models_empty q81.stage) q86 :);
        have q88 := (Rep.reidx (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (Rep.reidx (Rep.reidx q6 q20) q39) q46) q52) q54) q81 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q5
        (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i))))))) q87 q88 :); have q90 := (@Transfer.tr_std q81.stage Type (ParamV.Grid u (ParamV.D u)) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ q59 _ (fun i =>
        ParamV.Grid u (ParamV.D u)) (@Transfer.Prog.models_empty q81.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q63 _ (fun i => q5 (q20.run (q39.run (q46.run (q52.run (q54.run
        (q81.run i)))))) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q81.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q61 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q81.stage) q88)) :);
        have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ (HFin q63) _ (fun i => Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run
        (q81.run i)))))) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q81.stage) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ (HFin j) _ (fun i => Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run
        (q81.run i)))))))) q94 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q81.stage) q88)) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ (HPadV u.dim j) _ (fun i => Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i)))))) ^ (u.dim + 1)) × Fin (q5 (q20.run (q39.run
        (q46.run (q52.run (q54.run (q81.run i)))))))) q91 q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ q71 _ (fun i => ParamV.Grid u
        (ParamV.D u) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i)))))) ^ (u.dim + 1)) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i)))))))) (@Transfer.Prog.models_empty q81.stage) q98 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ (HFin k) _ (fun i => Fin (q22 (q39.run (q46.run (q52.run (q54.run (q81.run i))))))) q99 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx q73 q54) q81))) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ q78 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i)))))) ^ (u.dim + 1)) × Fin (q5 (q20.run (q39.run (q46.run
        (q52.run (q54.run (q81.run i)))))))) × Fin (q22 (q39.run (q46.run (q52.run (q54.run (q81.run i))))))) q87 q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q50 _ q71 _ (fun i => ParamV.Grid u (ParamV.D u) × Fin (q5
        (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i)))))) ^ (u.dim + 1)) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i)))))))) q102 q98 :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.1.2 ρ.1.2) q84 _ p _ q82 q103 q83 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFst._proof_1 q71 (HFin k)) _ q100 :); have q106 := (@Transfer.Prog.models_push q81.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q78 q71) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) q84
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q50 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q50 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q50 Transfer.Prog.empty q51) q78) q71) p) hpFst (fun i => ⟨⟨⟨⟨PUnit.unit, q48 (q52.run (q54.run (q81.run i)))⟩, (ParamV.Grid u (ParamV.D u) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run
        (q81.run i)))))) ^ (u.dim + 1)) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i)))))))) × Fin (q22 (q39.run (q46.run (q52.run (q54.run (q81.run i))))))⟩, ParamV.Grid u (ParamV.D u) × Fin (q5 (q20.run (q39.run
        (q46.run (q52.run (q54.run (q81.run i)))))) ^ (u.dim + 1)) × Fin (q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i)))))))⟩, q82 i⟩) (fun i => Port.fst) q104 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpSub._proof_1 q51 q78 q71 p hpFst) _ q106 :); have q108 := (@Transfer.Prog.models_push q81.stage ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (ParamV.Grid u (ParamV.D u) × Fin (ρ.2 ^ (u.dim + 1)) × Fin ρ.2))
        (HP q51 q71) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q50 Transfer.Prog.empty q51) j) (hpSub p hpFst) (fun i => ⟨⟨PUnit.unit, q48 (q52.run (q54.run
        (q81.run i)))⟩, q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i))))))⟩) (fun i => Port.sub (q82 i) Port.fst) q89 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q51) _ idxFin _ (fun i =>
        q55 (q81.run i)) q87 (Rep.reidx q56 q81) :); have q110 := (@Transfer.Prog.models_push q81.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => ρ.1.2 → ParamV.Grid u (ParamV.D u)) (Arr q51 q59) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj q51) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q50 Transfer.Prog.empty q51) idxFin) (readPoint (hpSub p hpFst)) (fun i => ⟨⟨PUnit.unit, q48 (q52.run (q54.run
        (q81.run i)))⟩, q55 (q81.run i)⟩) (fun i i_1 => ((Port.sub (q82 i) Port.fst).get i_1).1) q109 (Transfer.Prog.rep_read _ _ _ _ _ q85 _ q108) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2
        (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i))))))) q110 (Rep.reidx (Rep.reidx q111 q54) q81) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q84 _ p _ q82 q102 q83 :);
        have q118 := (Transfer.Prog.rep_read _ _ _ _ _ q114 _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q81.stage) q88) (@Rep.reidx _ _ _ k _
        (Rep.reidx q73 q54) q81)) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥D.K) q113 _ q115 _ (fun i => J.formal (ParamV.D u) (q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i))))))) (q22
        (q39.run (q46.run (q52.run (q54.run (q81.run i)))))) axis) q117 q118 :); have q121 := (@Transfer.Prog.models_push q81.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → ParamV.Grid u (ParamV.D u))) × ℕ)
        (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (HMatrix q51 q51 ↥D.K) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → ParamV.Grid u (ParamV.D u))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => ρ.1.2 → ParamV.Grid u (ParamV.D u)) (Arr q51 q59) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj q51) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q50 Transfer.Prog.empty q51) idxFin) (readPoint (hpSub p hpFst))) q4) q120 (fun i => ⟨⟨⟨⟨PUnit.unit, q48 (q52.run (q54.run (q81.run i)))⟩, q55 (q81.run i)⟩, fun i_1 => ((Port.sub (q82 i) Port.fst).get i_1).1⟩, q2 (q20.run
        (q39.run (q46.run (q52.run (q54.run (q81.run i))))))⟩) (fun i => Port.infM (q82 i) (J.formal (ParamV.D u) (q5 (q20.run (q39.run (q46.run (q52.run (q54.run (q81.run i))))))) (q22 (q39.run (q46.run (q52.run (q54.run
        (q81.run i)))))) axis)) q112 (Transfer.Prog.rep_read _ _ _ _ _ q116 _ q119) :); have q123 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → ParamV.Grid u
        (ParamV.D u))) × ℕ) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) => @LocalizesV u D.K _ _ D.arena (ParamV.D u) ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 0 (fluxV u) (Nat.cast ρ.1.2 * (10 * widthV u s)) (radiusV u) ρ.2) _ _ q121 :); have q127 := (fun
        (q124 : ShelfModel.Sample) => let q125 := (q52.run (q54.run (q81.run q124)) :); (q0 _ (q21 (q39.run (q46.run q125))) (q40 (q46.run q125)) (q47 q125) _ (q53 (q54.run (q81.run q124))) (q55 (q81.run q124)) (q82 q124) :) :);
        have q128 := (Transfer.finish (loc (readPoint (hpSub p hpFst)) 0 (widthV u s) (fluxV u) (radiusV u) q120 q4 D.arena) _ q123 q127 :); (Transfer.doneBase q81.stage _ q128 :) :); (Transfer.discharge _ _ q84 _ _ q80 q129 :) :);
        (Transfer.discharge _ _ (FintObj q51) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q50 _ q51 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q50 _ _ q48 q49 q52))) q130 :) :);
        (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty _ _ q49) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46.stage (Type 1) Type) q134 :) :); (Transfer.dischargeProof _ _ _ hp _ q45 q136 :) :);
        (Transfer.dischargeProof _ _ _ ht _ q38 q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage Type ℕ) q138 :) :); (Transfer.dischargeProof _ _ _ hl _ q19 q140 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q143 :)
      exact Transfer.doneClose _ _ q145); clear j k hj hk p hl ht hp ne; intro capture j hl k ht hp capture ne capture p)
  refine (((hp k axis).loc ?_).weaken ?_ le_rfl).inflate p <;>
    unfold formalTauV <;> (first
                           | (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _
                              let q2 : ℝ := Nat.cast (ParamV.D u)
                              let q4 : ℝ := Nat.cast (Param.r u.base)
                              let q5 := Real.log q4
                              let q6 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
                              let q7 := HeckeWeil.Money.scale 1 q6
                              let q8 := HeckeWeil.Money.scale 100 q5
                              let q9 : ℝ := Nat.cast u.base.t
                              let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q9)
                              let q11 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q9
                              let q13 := Real.log (q4 ^ 100)
                              let q14 := Real.log (ParamV.P u)
                              let q17 := ParamV.P u ^ 20000000
                              let q18 := q17⁻¹
                              let q19 := Real.log q18
                              let q20 := Real.log q17
                              let q21 := q6 ^ 3000
                              let q22 := Real.log q21
                              let q23 := Real.log q6
                              let q24 := HeckeWeil.Money.scale 3000 q23
                              let q25 := q6 ^ 2
                              let q26 := Real.log q25
                              let q27 := HeckeWeil.Money.scale 2 q23
                              let q28 := q2 ^ 2
                              let q29 := q28⁻¹
                              let q30 := Real.log q29
                              let q31 := Real.log q28
                              let q32 := s * Nat.cast qi1
                              let q33 := q25 * q32
                              let q34 := HeckeWeil.Money.NormLemma.qp 1 0 * q33
                              let q35 := Real.log q34
                              let q36 := Real.log q33
                              let q37 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q36
                              let q38 := Real.log q32
                              let q39 := q26 + q38
                              let q40 := Real.log (Nat.cast qi1)
                              let q41 := Real.log (Nat.cast qi1 * q17)
                              let q42 := q40 + q20
                              let q43 := s * (Nat.cast qi1 * q17)
                              let q44 := Real.log q43
                              let q45 := Real.log s + q41
                              let q46 := Real.log (q29 * q43)
                              let q47 := q30 + q44
                              let q48 := q28 * Nat.cast j
                              let q49 := Real.log q48
                              let q50 := Real.log (Nat.cast j)
                              let q51 := q31 + q50
                              let q52 := q21 * q48
                              let q53 := q18 * q52
                              let q54 := Real.log q53
                              let q55 := Real.log q52
                              let q56 := q19 + q55
                              let q57 := q22 + q49
                              let q58 := q6 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999
                              let q59 := Real.log q58
                              let q60 := Real.log q5
                              let q61 := Real.log q14
                              let q79 := Real.log q9
                              have q97 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q20
                              let q98 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q19
                              let q99 := HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 q60
                              let q100 := HeckeWeil.Money.scale 306995507200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098831591576279632 q23
                              let q101 := q99 + q100
                              have q102 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q97)
                              have q103 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1))) _ q102
                              let q104 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q22
                              let q105 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q31
                              let q106 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q49
                              let q107 := q105 + q106
                              let q108 := HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 99 0)) + q104 + q107
                              let q109 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q55
                              let q110 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q50 + q109
                              let q111 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q54
                              let q112 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q26
                              let q113 := q111 + q112
                              let q114 := q110 + q113
                              let q115 := q108 + q114
                              let q116 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q38
                              let q117 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 (Real.log s)
                              let q118 := q116 + q117
                              let q119 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q40
                              let q120 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q36
                              let q121 := q119 + q120
                              let q122 := q118 + q121
                              let q123 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q35
                              let q124 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q30
                              let q125 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q41
                              let q126 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q44
                              let q127 := q125 + q126
                              let q128 := q122 + (q123 + q124 + q127)
                              let q129 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q46
                              let q130 := Real.log q11
                              let q131 := HeckeWeil.Money.scale 13705818699098368 q130
                              let q132 := HeckeWeil.Money.scale 13705818699098368 q79
                              let q133 := q131 + q132
                              let q134 := q129 + HeckeWeil.Money.scale 13705818699098368 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q133
                              let q135 := HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 q61
                              let q136 := HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 q59
                              let q137 := q135 + q136
                              let q138 := q137 + (HeckeWeil.Money.scale 13705818699098368 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))))
                              let q139 := q134 + q138
                              let q140 := q128 + q139
                              have q141 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q103)
                              have q142 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q19
                              let q143 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q20
                              have q144 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payRight _ _ _ q143 _ q142)
                              have q145 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1))) _ q144
                              have q146 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q145)
                              let q148 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q19
                              let q149 := q143 + q148
                              have q150 := HeckeWeil.Money.payRight _ _ _ q149 _ (@HeckeWeil.Money.payRight 307200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013715060895378000 _ q100 q99 q23
                                (@HeckeWeil.Money.payLeaf 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 307200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013715060895378000 q23))
                              have q151 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1))) _ q150
                              have q152 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q151)
                              let q153 := HeckeWeil.Money.scale 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1)) + (q149 + (q99 + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 q23))
                              have q154 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 3000 (q153 + q115 + q140)
                                (HeckeWeil.Money.scale 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1)) + (q149 + q101) + q115 + q140) q23 q152
                              have q155 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q22
                              have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 99 0))) _ q155
                              have q157 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q156)
                              have q158 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payRight _ _ _ q153 _ q157)
                              let q160 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q22
                              let q161 := HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q160
                              let q162 := q161 + q107
                              have q163 := HeckeWeil.Money.payRight _ _ _ q162 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ q113 q110 q26
                                (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ q112 q111 q26
                                (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q26)))
                              have q164 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payRight _ _ _ q153 _ q163)
                              have q165 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log 1))) _
                                (@HeckeWeil.Money.payRight 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 _ _ q149 q23
                                (@HeckeWeil.Money.payRight 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 _ _ q99 q23
                                (@HeckeWeil.Money.payLeaf 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q23)))
                              let q166 := HeckeWeil.Money.scale 0 q26
                              let q167 := q110 + (q111 + q166)
                              let q168 := q162 + q167
                              have q169 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q168 _ q165)
                              let q170 := q99 + HeckeWeil.Money.scale 306995200204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000085125674054831884 q23
                              let q171 := q149 + q170
                              let q172 := HeckeWeil.Money.scale 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log 1)) + q171
                              have q173 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 2 (q153 + q168 + q140) (q172 + q168 + q140) q23 q169
                              have q176 := HeckeWeil.Money.payLeft _ _ _ q167 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q107 _ q161 q31
                                (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q105 _ q106 q31
                                (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q31)))
                              have q177 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q176)
                              have q178 := HeckeWeil.Money.payRight _ _ _ q122 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ q127 q30
                                (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q124 _ q123 q30
                                (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q30)))
                              let q179 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q31 + q106
                              let q180 := q161 + q179 + q167
                              let q181 := q172 + q180
                              have q182 := HeckeWeil.Money.payRight _ _ _ q181 _ (HeckeWeil.Money.payLeft _ _ _ q139 _ q178)
                              have q184 := HeckeWeil.Money.payLeaf 0 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                              have q185 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q184
                              have q186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log 1)) _ q185
                              have q187 := HeckeWeil.Money.payLeft _ _ _ q180 _ (HeckeWeil.Money.payLeft _ _ _ q171 _ q186)
                              let q188 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q30
                              let q189 := q122 + (q123 + q188 + q127)
                              let q190 := q189 + q139
                              let q191 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1)) + q171 + q180
                              let q192 := q191 + q190
                              have q193 := HeckeWeil.Money.payScale 13705818699098368 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q192 (q181 + q190) 1
                                (HeckeWeil.Money.payLeft _ _ _ q190 _ q187)
                              have q194 := HeckeWeil.Money.payLeaf 13705818699098368 13705818699098368 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                              have q195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q194
                              have q196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log 1)) _ q195
                              have q197 := HeckeWeil.Money.payLeft _ _ _ q180 _ (HeckeWeil.Money.payLeft _ _ _ q171 _ q196)
                              have q198 := HeckeWeil.Money.payScale 13705818699098368 1 q192 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27411637398196736
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1)) + q171 + q180 + q190) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                (HeckeWeil.Money.payLeft _ _ _ q190 _ q197)
                              have q200 := HeckeWeil.Money.payLeaf 13705818699098368 13705818699098368 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                              have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))) _ q200
                              have q202 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q201)
                              have q203 := HeckeWeil.Money.payRight _ _ _ q191 _ (HeckeWeil.Money.payRight _ _ _ q189 _ q202)
                              have q205 := HeckeWeil.Money.payLeaf 13705818699098368 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071410711981803264 (Real.log 1)
                              have q206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0))) _ q205
                              have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q206
                              have q208 := HeckeWeil.Money.payLeft _ _ _ q180 _ (HeckeWeil.Money.payLeft _ _ _ q171 _ q207)
                              let q209 := q189 + (q134 + (q137 + (HeckeWeil.Money.scale 27411637398196736 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))))))
                              have q212 := HeckeWeil.Money.payLeft _ _ _ q167 _ (@HeckeWeil.Money.payLeft 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 _ q161 q179 _
                                (@HeckeWeil.Money.payLeft 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 _ _ q160 _
                                (@HeckeWeil.Money.payLeaf 0 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 _)))
                              let q213 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13705818699098368 (Real.log 1)) + q171
                              have q214 := HeckeWeil.Money.payLeft _ _ _ q209 _ (HeckeWeil.Money.payRight _ _ _ q213 _ q212)
                              have q215 := HeckeWeil.Money.payLeaf 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                              have q216 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))) _ q215
                              have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27411637398196736 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q216
                              have q218 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q217)
                              let q219 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q160
                              let q220 := q219 + q179
                              let q221 := q220 + q167
                              let q222 := q213 + q221
                              have q223 := HeckeWeil.Money.payRight _ _ _ q222 _ (HeckeWeil.Money.payRight _ _ _ q189 _ q218)
                              let q224 := q137 + (HeckeWeil.Money.scale 27411637398196736 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 613990400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170233061361803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))))
                              let q225 := q134 + q224
                              let q226 := q189 + q225
                              let q227 := q222 + q226
                              have q228 := HeckeWeil.Money.payScale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 1 (q222 + q209) q227 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 24 0)) q223
                              have q229 := HeckeWeil.Money.payLeaf 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                              have q230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 613990400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170233061361803264 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 24 0))) _ q229
                              have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27411637398196736 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q230
                              have q232 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q231)
                              have q233 := HeckeWeil.Money.payRight _ _ _ q222 _ (HeckeWeil.Money.payRight _ _ _ q189 _ q232)
                              have q235 := HeckeWeil.Money.payLeaf 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000 613990400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170233061361803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q236 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13705818699098368 (Real.log 1)) _ q235
                              have q237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q236
                              have q238 := HeckeWeil.Money.payLeft _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q171 _ q237)
                              have q239 := HeckeWeil.Money.payScale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 2 q227
                                (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000763167157641803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13705818699098368 (Real.log 1)) + q171 + q221 + q226) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                (HeckeWeil.Money.payLeft _ _ _ q226 _ q238)
                              have q240 := HeckeWeil.Money.payLeaf 13705818699098368 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log 1)
                              have q241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2653679700102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000763167157641803264 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0))) _ q240
                              have q242 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q241
                              have q243 := HeckeWeil.Money.payLeft _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q171 _ q242)
                              have q244 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q239 (HeckeWeil.Money.payLeft _ _ _ q226 _ q243)
                              have q246 := HeckeWeil.Money.payRight _ _ _ q122 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ q127 q35
                                (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ q123 q188 q35
                                (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q35)))
                              have q247 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000763167157641803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000
                                (Real.log 1)) + q171 + q221) _ (HeckeWeil.Money.payLeft _ _ _ q225 _ q246)
                              have q248 := HeckeWeil.Money.payLeaf 2653679700102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000763167157641803264 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1)) _ q248
                              have q250 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q249
                              have q251 := HeckeWeil.Money.payLeft _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q171 _ q250)
                              let q252 := HeckeWeil.Money.scale 0 q35
                              let q253 := q252 + q188
                              let q254 := q253 + q127
                              let q255 := q122 + q254 + q225
                              have q256 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q36
                              have q257 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q119 _ q256)
                              have q258 := HeckeWeil.Money.payLeft _ _ _ q225 _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q257)
                              let q259 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1)) + q171
                              have q260 := HeckeWeil.Money.payRight _ _ _ (q259 + q221) _ q258
                              have q261 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q255 _ q251) q260
                              have q263 := HeckeWeil.Money.payRight _ _ _ q220 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ q113 q110 q26
                                (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q166 q112 q111 q26
                                (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q26)))
                              have q264 := HeckeWeil.Money.payLeft _ _ _ q255 _ (HeckeWeil.Money.payRight _ _ _ q259 _ q263)
                              have q265 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q38
                              have q266 := HeckeWeil.Money.payLeft _ _ _ q121 _ (HeckeWeil.Money.payLeft _ _ _ q117 _ q265)
                              have q267 := HeckeWeil.Money.payLeft _ _ _ q225 _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q266)
                              let q268 := q220 + q114
                              let q269 := q259 + q268
                              have q270 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q264 (HeckeWeil.Money.payRight _ _ _ q269 _ q267)
                              have q273 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126
                                (Real.log s)
                              have q274 := HeckeWeil.Money.payLeft _ _ _ q121 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q273)
                              have q275 := HeckeWeil.Money.payLeft _ _ _ q225 _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q274)
                              let q276 := q116 + HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 (Real.log s)
                              have q277 := HeckeWeil.Money.payRight _ _ _ q276 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q119 _ q120 q40
                                (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q40))
                              have q278 := HeckeWeil.Money.payLeft _ _ _ q225 _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q277)
                              have q279 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q269 _ q275) (HeckeWeil.Money.payRight _ _ _ q269 _ q278)
                              have q281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1))) _
                                (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ q149 q170 q20
                                (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ q143 q148 q20 q97))
                              have q282 := HeckeWeil.Money.payLeft _ _ _
                                (q276 + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q40 + q120) + q254 + q225) _
                                (HeckeWeil.Money.payLeft _ _ _ q268 _ q281)
                              have q283 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ _ q40 q278) q282
                              have q284 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q41
                              have q285 := HeckeWeil.Money.payRight _ _ _ q253 _ (HeckeWeil.Money.payLeft _ _ _ q126 _ q284)
                              have q286 := HeckeWeil.Money.payRight _ _ _ (q276 + q121) _ q285
                              let q287 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q20
                              let q288 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000
                                (Real.log 1)) + (q287 + q148 + q170)
                              let q289 := q288 + q268
                              have q290 := HeckeWeil.Money.payRight _ _ _ q289 _ (HeckeWeil.Money.payLeft _ _ _ q225 _ q286)
                              have q292 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q44
                              have q293 := HeckeWeil.Money.payRight _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q125 _ q292)
                              have q294 := HeckeWeil.Money.payLeft _ _ _ q225 _ (HeckeWeil.Money.payRight _ _ _ q122 _ q293)
                              have q296 := HeckeWeil.Money.payRight _ _ _ q122 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ q253 q127 q30
                                (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q124 q188 q252 q30
                                (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q30)))
                              have q297 := HeckeWeil.Money.payRight _ _ _ q289 _ (HeckeWeil.Money.payLeft _ _ _ q225 _ q296)
                              have q298 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q297 (HeckeWeil.Money.payRight _ _ _ q289 _ q294)
                              have q299 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q46
                              have q300 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13705818699098368 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q299
                              have q301 := HeckeWeil.Money.payLeft _ _ _ q224 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q300)
                              let q302 := q122 + (q252 + q124 + q127)
                              have q303 := HeckeWeil.Money.payRight _ _ _ q289 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q301)
                              have q307 := HeckeWeil.Money.payRight _ _ _ q219 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q105 _ q106 q31
                                (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q31))
                              let q308 := HeckeWeil.Money.scale 0 q50
                              let q309 := q308 + q109
                              let q310 := q309 + q113
                              have q311 := HeckeWeil.Money.payRight _ _ _ q288 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q307)
                              let q312 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q46
                              let q313 := q312 + HeckeWeil.Money.scale 13705818699098368 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                              let q314 := q313 + q133
                              let q315 := q302 + (q314 + q224)
                              have q316 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q308 _ q109 q50
                                (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q50))
                              have q317 := HeckeWeil.Money.payRight _ _ _ q288 _ (HeckeWeil.Money.payRight _ _ _ q220 _ q316)
                              have q318 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q315 _ q311) (HeckeWeil.Money.payLeft _ _ _ q315 _ q317)
                              have q319 := HeckeWeil.Money.payLeft _ _ _ q310 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q107 _ q219 q49
                                (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q106 _ q105 q49
                                (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q49)))
                              have q320 := HeckeWeil.Money.payLeft _ _ _ q315 _ (HeckeWeil.Money.payRight _ _ _ q288 _ q319)
                              have q322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1))) _
                                (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ q170 q19
                                (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q98 q148 q287 q19 q142))
                              let q323 := q219 + (q105 + HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q49)
                              let q324 := HeckeWeil.Money.scale 0 q55
                              let q325 := q308 + q324
                              have q326 := HeckeWeil.Money.payLeft _ _ _ (q323 + (q325 + q113)) _ q322
                              have q327 := HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q55
                              have q328 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q308 _ q327)
                              have q329 := HeckeWeil.Money.payRight _ _ _ q288 _ (HeckeWeil.Money.payRight _ _ _ q323 _ q328)
                              have q330 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q315 _ q326) (HeckeWeil.Money.payLeft _ _ _ q315 _ q329)
                              have q331 := HeckeWeil.Money.payRight _ _ _ q323 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q113 _ q325 q54
                                (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q111 _ q112 q54
                                (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q54)))
                              let q332 := q287 + q98
                              let q333 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000
                                (Real.log 1)) + (q332 + q170)
                              have q334 := HeckeWeil.Money.payLeft _ _ _ q315 _ (HeckeWeil.Money.payRight _ _ _ q333 _ q331)
                              let q336 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 q54 + q112
                              let q337 := q325 + q336
                              have q338 := HeckeWeil.Money.payLeft _ _ _ q337 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ q219 q107 q22
                                (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q104 q160 _ q22 q155))
                              have q339 := HeckeWeil.Money.payLeft _ _ _ q315 _ (HeckeWeil.Money.payRight _ _ _ q333 _ q338)
                              have q340 := HeckeWeil.Money.payLeft _ _ _ q337 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q107 _ q219 q49
                                (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q106 _ q105 q49
                                (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q49)))
                              have q341 := HeckeWeil.Money.payLeft _ _ _ q315 _ (HeckeWeil.Money.payRight _ _ _ q333 _ q340)
                              have q342 := HeckeWeil.Money.payLeft _ _ _ q336 _ (HeckeWeil.Money.payRight _ _ _ q308 _ q327)
                              let q343 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q104 + q107
                              have q344 := HeckeWeil.Money.payRight _ _ _ q333 _ (HeckeWeil.Money.payRight _ _ _ q343 _ q342)
                              have q347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27411637398196736 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 613990400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170233061361803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 _ q136 q135 q59
                                (@HeckeWeil.Money.payLeaf 0 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 q59))
                              have q348 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payRight _ _ _ q314 _ q347)
                              let q349 := q309 + q336
                              let q350 := q343 + q349
                              let q351 := q333 + q350
                              let q352 := HeckeWeil.Money.scale 0 q59
                              let q353 := q135 + q352
                              let q354 := q353 + (HeckeWeil.Money.scale 27411637398196736 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 613990400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170233061361803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))))
                              let q355 := q302 + (q314 + q354)
                              let q356 := q351 + q355
                              have q357 := HeckeWeil.Money.payScale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380 1000000 q356 (q351 + q315) q59
                                (HeckeWeil.Money.payRight _ _ _ q351 _ q348)
                              have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1))) _
                                (@HeckeWeil.Money.payRight 306995506995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822448202349380 q170 _ q332 q23
                                (@HeckeWeil.Money.payRight 306995506995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822448202349380 _ _ q99 q23
                                (@HeckeWeil.Money.payLeaf 306995200204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000085125674054831884 306995506995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822448202349380 q23)))
                              have q359 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q358)
                              have q360 := HeckeWeil.Money.payScale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380 1000001 q356
                                (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000
                                (Real.log 1)) + (q332 + (q99 + HeckeWeil.Money.scale 613990707200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183948122257181264 q23)) + q350 + q355) q23 q359
                              have q362 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1))) _
                                (@HeckeWeil.Money.payRight 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 q101 _ q332 q23
                                (@HeckeWeil.Money.payRight 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 q100 _ q99 q23
                                (@HeckeWeil.Money.payLeaf 306995507200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098831591576279632 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 q23)))
                              have q363 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q362)
                              have q364 := HeckeWeil.Money.payLeaf 0 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                              have q365 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q364)
                              let q366 := q332 + q101
                              have q367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000
                                (Real.log 1)) + q366) _ (HeckeWeil.Money.payLeft _ _ _ q349 _ q365)
                              have q368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1))) _
                                (@HeckeWeil.Money.payRight 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 q101 _ q332 q60
                                (@HeckeWeil.Money.payLeft 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 q99 _ q100 q60
                                (@HeckeWeil.Money.payLeaf 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 q60)))
                              let q369 := q108 + q349
                              have q370 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q368)
                              have q371 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q355 _ q367) q370
                              have q377 := fun (q372 : 0 < q21) (q373 : 0 ≤ q6) => have q376 := (fun (q374 : q6 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 2999 q373 q374) q372 :);
                                (HeckeWeil.Money.refuteLe _ _ q376 :)
                              have q380 := HeckeWeil.Money.payLeaf 0 13705818699098368 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                              let q381 := HeckeWeil.Money.scale 0 q79
                              have q382 := HeckeWeil.Money.payLeft _ _ _ (q131 + q381) _ (HeckeWeil.Money.payRight _ _ _ q312 _ q380)
                              have q383 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q382)
                              let q384 := q332 + (HeckeWeil.Money.scale 613990400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183938880060901632 q60 + q100)
                              let q385 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000
                                (Real.log 1)) + q384 + q369
                              have q386 := HeckeWeil.Money.payRight _ _ _ q131 _ (HeckeWeil.Money.payLeaf 0 13705818699098368 q79)
                              have q387 := HeckeWeil.Money.payRight 13705818699098368 (q131 + q381) q133 q313 q79 q386
                              have q388 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q387)
                              have q389 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q385 _ q383) (HeckeWeil.Money.payRight _ _ _ q385 _ q388)
                              have q390 := HeckeWeil.Money.payLeaf 13705818699098368 13705818699098368 q130
                              let q391 := q312 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                              have q392 := HeckeWeil.Money.payRight _ _ _ q391 _ (HeckeWeil.Money.payLeft _ _ _ q381 _ q390)
                              have q393 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q392)
                              let q397 := HeckeWeil.Money.scale 27411637398196736 q130
                              let q398 := q391 + (q397 + q381)
                              have q399 := HeckeWeil.Money.payRight _ _ _ q398 _
                                (@HeckeWeil.Money.payRight 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 _ _ q353 _ q217)
                              have q400 := HeckeWeil.Money.payRight _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q399)
                              let q401 := q302 + (q398 + (q353 + (HeckeWeil.Money.scale 27411637398196736 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))))))
                              let q402 := q385 + q401
                              have q403 := HeckeWeil.Money.payScale 74950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020780402998267 4096 q402 (q385 + (q302 + (q398 + q354))) (Real.log
                                (HeckeWeil.Money.NormLemma.qp 24 0)) q400
                              have q404 := HeckeWeil.Money.payLeaf 2653679700204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000763171729328768390 1425698900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000395284825833034874
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q405 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1)) _ q404
                              have q406 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q405
                              have q407 := HeckeWeil.Money.payLeft _ _ _ q369 _ (HeckeWeil.Money.payLeft _ _ _ q384 _ q406)
                              let q408 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4079378600204800000000000000000000000000000000000000000000000000000000000000000000000000000000000001158456555161803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1)) + q384
                              let q409 := q408 + q369
                              have q410 := HeckeWeil.Money.payScale 74950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020780402998267 19022 q402 (q409 + q401) (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q401 _ q407)
                              have q413 := HeckeWeil.Money.payRight _ _ _ q409 _ (@HeckeWeil.Money.payRight 13705818699098368 _ _ q302 _ (@HeckeWeil.Money.payRight 13705818699098368 _ _ q398 _
                                (@HeckeWeil.Money.payRight 13705818699098368 _ _ q353 _ q201)))
                              have q414 := HeckeWeil.Money.payRight _ _ _ q397 _ (HeckeWeil.Money.payLeaf 0 13705818699098368 q79)
                              let q415 := q353 + (HeckeWeil.Money.scale 13705818699098368 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))))
                              have q416 := HeckeWeil.Money.payLeft _ _ _ q415 _ (HeckeWeil.Money.payRight _ _ _ q391 _ q414)
                              have q417 := HeckeWeil.Money.payRight _ _ _ q409 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q416)
                              have q418 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q299
                              let q419 := q397 + q132
                              have q420 := HeckeWeil.Money.payLeft _ _ _ q415 _ (HeckeWeil.Money.payLeft _ _ _ q419 _ q418)
                              have q421 := HeckeWeil.Money.payRight _ _ _ q409 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q420)
                              have q422 := HeckeWeil.Money.payLeft _ _ _ q336 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q308 _ q109 q50
                                (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q50))
                              have q423 := HeckeWeil.Money.payRight _ _ _ q408 _ (HeckeWeil.Money.payRight _ _ _ q108 _ q422)
                              let q424 := q129 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                              let q425 := q424 + q419
                              have q426 := HeckeWeil.Money.payLeft _ _ _ (q302 + (q425 + q415)) _ q423
                              have q428 := HeckeWeil.Money.payLeaf 0 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 q61
                              have q429 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13705818699098368 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q352 _ q428)
                              have q430 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payRight _ _ _ q425 _ q429)
                              let q431 := q108 + (q110 + q336)
                              let q432 := q408 + q431
                              have q433 := HeckeWeil.Money.payLeaf 0 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 q59
                              let q434 := HeckeWeil.Money.scale 0 q61
                              have q435 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13705818699098368 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q434 _ q433)
                              have q436 := HeckeWeil.Money.payRight _ _ _ q302 _ (HeckeWeil.Money.payRight _ _ _ q425 _ q435)
                              have q441 := fun (q437 : 0 < q6) => have q440 := (fun (q438 : q5 ≤ 0) => have q439 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q5) q438 :); (HeckeWeil.Money.absurdLe _ _ q439 q437 :) :);
                                (HeckeWeil.Money.refuteLe _ _ q440 :)
                              have q446 := HeckeWeil.Money.payLeaf 2237407400204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000565522458881803264 1841971200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q447 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1)) _ q446
                              have q448 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q447
                              let q449 := q332 + (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 q60 + q100)
                              have q450 := HeckeWeil.Money.payLeft _ _ _ q431 _ (HeckeWeil.Money.payLeft _ _ _ q449 _ q448)
                              let q451 := q302 + (q425 + (q434 + q136 + (HeckeWeil.Money.scale 13705818699098368 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))))))
                              let q452 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2237407400204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000565522458881803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000
                                (Real.log 1)) + q449 + q431
                              have q453 := HeckeWeil.Money.payScale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 6 (q452 + q451)
                                (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4079378600204800000000000000000000000000000000000000000000000000000000000000000000000000000000000001158456555161803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000
                                (Real.log 1)) + q449 + q431 + q451) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q451 _ q450)
                              have q454 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4079378600204800000000000000000000000000000000000000000000000000000000000000000000000000000000000001158456555161803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1))) _
                                (@HeckeWeil.Money.payRight 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 _ _ q332 q60
                                (@HeckeWeil.Money.payLeft 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 _ _ q100 q60
                                (@HeckeWeil.Money.payLeaf 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 q60)))
                              have q455 := HeckeWeil.Money.payLeft _ _ _ q451 _ (HeckeWeil.Money.payLeft _ _ _ q431 _ q454)
                              have q456 := HeckeWeil.Money.payRight _ _ _ q302 _
                                (@HeckeWeil.Money.payRight 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 _ q138 q425 q61
                                (@HeckeWeil.Money.payLeft 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 _ q137 _ q61
                                (@HeckeWeil.Money.payLeft 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 q434 q135 q136 q61 q428)))
                              have q461 := HeckeWeil.Money.payRight _ _ _ q302 _ (@HeckeWeil.Money.payLeft 13705818699098368 _ q425 q138 q130 (@HeckeWeil.Money.payRight 13705818699098368 q133 q419 q424 q130
                                (@HeckeWeil.Money.payLeft 13705818699098368 q131 q397 q132 q130 q390)))
                              have q462 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2237407400204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000565522458881803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1))) _
                                (@HeckeWeil.Money.payRight 13705818699098368 _ q101 q332 q60 (@HeckeWeil.Money.payLeft 13705818699098368 _ q99 q100 q60
                                (@HeckeWeil.Money.payLeaf 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 13705818699098368 q60)))
                              let q463 := q424 + q133 + q138
                              let q464 := q302 + q463
                              have q465 := HeckeWeil.Money.payLeft _ _ _ q464 _ (HeckeWeil.Money.payLeft _ _ _ q431 _ q462)
                              have q467 := HeckeWeil.Money.payRight _ _ _ q110 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q111 _ q112 q54
                                (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q54))
                              let q468 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2237407400204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000565522458881803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098822349380000000 (Real.log 1)) + q366
                              have q469 := HeckeWeil.Money.payRight _ _ _ q468 _ (HeckeWeil.Money.payRight _ _ _ q108 _ q467)
                              have q470 := HeckeWeil.Money.payRight _ _ _ q122 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ q127 q35
                                (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q252 q123 q124 q35
                                (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q35)))
                              have q471 := HeckeWeil.Money.payRight _ _ _ (q468 + q115) _ (HeckeWeil.Money.payLeft _ _ _ q463 _ q470)
                              have q473 := HeckeWeil.Money.payLeaf 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 13705818699098368 (Real.log 1)
                              have q474 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2237407400204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000565522458881803264 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0))) _ q473
                              have q475 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q474
                              have q476 := HeckeWeil.Money.payLeft _ _ _ q115 _ (HeckeWeil.Money.payLeft _ _ _ q366 _ q475)
                              let q477 := q128 + q463
                              have q478 := HeckeWeil.Money.payLeaf 2237407400204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000565522458881803264 27411637398196736 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q479 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log 1)) _ q478
                              have q480 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q479
                              have q481 := HeckeWeil.Money.payLeft _ _ _ q115 _ (HeckeWeil.Money.payLeft _ _ _ q366 _ q480)
                              let q482 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2237407400204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1)) + q366 + q115
                              have q483 := HeckeWeil.Money.payScale 13705818699098368 2 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2237407400204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000565522458881803264
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1)) + q366 + q115 + q477) (q482 + q477) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q477 _ q481)
                              have q484 := HeckeWeil.Money.payRight _ _ _ q128 _ (@HeckeWeil.Money.payLeft 13705818699098368 _ q134 q138 _ (@HeckeWeil.Money.payLeft 13705818699098368 q424 _ q133 _
                                (@HeckeWeil.Money.payRight 13705818699098368 _ _ q129 _ q380)))
                              have q485 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q483 (HeckeWeil.Money.payRight _ _ _ q482 _ q484)
                              have q486 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q490 := HeckeWeil.Money.payLeaf 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000 197718100102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q491 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632 (Real.log 1)) _ q490
                              have q492 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q491
                              have q493 := HeckeWeil.Money.payLeft _ _ _ q115 _ (HeckeWeil.Money.payLeft _ _ _ q366 _ q492)
                              let q494 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1)) + q366 + q115 + q140
                              have q495 := HeckeWeil.Money.payScale 19771810010240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q494 (q482 + q140) (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q140 _ q493)
                              have q496 := HeckeWeil.Money.payScale 19771810010240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q494
                                (HeckeWeil.Money.scale 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 13705818699098368
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2039689300102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000592934096280000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085116530680901632
                                (Real.log 1)) + q366 + q115 + q140) 1 (@HeckeWeil.Money.payLeft 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q140 _
                                (@HeckeWeil.Money.payLeft 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q115 _
                                (@HeckeWeil.Money.payLeft 137058186990983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q366 _ q186)))
                              have q502 := fun (q3 : q7 = q8 → q10 = q11 → 0 < q6 → q5 ≤ q10 → 0 < q11) (q12 : q7 = q8 → q13 = q8 → q13 ≤ q14 → 0 < q6 → HeckeWeil.Money.scale 32 q5 ≤ q14)
                                (q15 : q7 = q8 → q13 = q8 → q13 ≤ q14 → 0 < q6 → HeckeWeil.Money.scale 64 q5 < q14) (q16 : q19 = -q20 → q22 = q24 → q26 = q27 → q30 = -q31 → Real.log 1 = 0 → Real.log
                                (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → q35 = q37 → q36 = q39 → q38 = Real.log s + q40 → q41 = q42 → q44 = q45 → q46 = q47 → q49 = q51 → q54 = q56 → q55 = q57 → HeckeWeil.Money.scale 1000000 q59 = HeckeWeil.Money.scale 1000001 q23 → q23 = Real.log
                                (HeckeWeil.Money.NormLemma.qp 99 0) + q60 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q46 ≤ q50 → q61 ≤ q59 → HeckeWeil.Money.scale 6 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + q60 < q61 → q54 ≤ q35 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q62 : q54 ≤ q35) (q63 : q11 ≤ q5) (q64 : q55 = q57) (q65 : 0 < q21)
                                (q66 : q54 = q56) (q67 : q49 = q51) (q68 : q46 ≤ q50) (q69 : q46 = q47) (q70 : q44 = q45) (q71 : q41 = q42) (q72 : q38 = Real.log s + q40) (q73 : q36 = q39) (q74 : q35 = q37) (q75 : q13 ≤ q14)
                                (q76 : q5 ≤ q10) (q77 : q10 = q11) (q78 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q79)
                                (q80 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q81 : Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q82 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q83 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                (q84 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q85 : Real.log 1 = 0) (q86 : q14 ≤ q58) (q87 : Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                (q88 : HeckeWeil.Money.scale 1
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                (q89 : q13 = q8) (q90 : q30 = -q31) (q91 : q26 = q27) (q92 : q22 = q24) (q93 : q7 = q8) (q94 : q19 = -q20) (q95 : @LT.lt ℝ _ 0 1) => have q147 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (HeckeWeil.Money.payNeg _ _ _ _ q141) q146 (HeckeWeil.Money.flipEq _ _ q94) :); have q159 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q154 q158 (HeckeWeil.Money.flipEq _ _ q92) :);
                                have q174 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q164 q173 (HeckeWeil.Money.weakenEq _ _ q91) :); have q175 := (HeckeWeil.Money.stepLL _ _ _ q147 (HeckeWeil.Money.stepLL _ _ _ q159 q174) :);
                                have q183 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q177) q182 (HeckeWeil.Money.flipEq _ _ q90) :); have q199 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q193 q198
                                (@HeckeWeil.Money.flipEq _ _ q88) :); have q204 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q190 _ q197) q203 (@HeckeWeil.Money.flipEq _ _ q87) :);
                                have q210 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q209 _ q208)
                                (@HeckeWeil.Money.payZero 306995200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071410711981803264 _) (HeckeWeil.Money.weakenEq _ _ q85) :);
                                have q211 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q183 q199) (HeckeWeil.Money.stepLL _ _ _ q204 q210) :); have q234 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q214
                                (HeckeWeil.Money.payPlus _ _ _ _ _ _ q228 q233) (@HeckeWeil.Money.weakenEq _ _ q82) :); have q245 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q233 q244 (@HeckeWeil.Money.weakenEq _ _ q81) :);
                                have q262 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q247 q261 (HeckeWeil.Money.weakenEq _ _ q74) :); have q271 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q260 q270 (HeckeWeil.Money.weakenEq _ _ q73) :);
                                have q272 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q234 q245) (HeckeWeil.Money.stepLL _ _ _ q262 q271) :); have q280 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (HeckeWeil.Money.payRight _ _ _ q269 _ q267) q279 (HeckeWeil.Money.weakenEq _ _ q72) :); have q291 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q283 q290 (HeckeWeil.Money.flipEq _ _ q71) :);
                                have q295 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ _ _ q41
                                (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q255 _ q289 _ q275) q290) (HeckeWeil.Money.payRight _ _ _ q289 _ q294)
                                (HeckeWeil.Money.flipEq _ _ q70) :); have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q298 q303 (HeckeWeil.Money.flipEq _ _ q69) :); have q305 := (HeckeWeil.Money.stepLL _ _ _
                                (HeckeWeil.Money.stepLL _ _ _ q280 q291) (HeckeWeil.Money.stepLL _ _ _ q295 q304) :); have q306 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q175 q211)
                                (HeckeWeil.Money.stepLL _ _ _ q272 q305) :); have q321 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q318 q320 (HeckeWeil.Money.flipEq _ _ q67) :); have q335 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q330 q334
                                (HeckeWeil.Money.flipEq _ _ q66) :); have q345 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q339 q341) (HeckeWeil.Money.payLeft _ _ _ q315 _ q344)
                                (HeckeWeil.Money.flipEq _ _ q64) :); have q346 := (HeckeWeil.Money.stepLL _ _ _ q321 (HeckeWeil.Money.stepLL _ _ _ q335 q345) :); have q427 := (HeckeWeil.Money.stepLL _ _ _
                                (HeckeWeil.Money.payLe _ _ _ _ _ _ q413 q417 q78) (HeckeWeil.Money.payLe _ _ _ _ _ _ q421 q426 q68) :); have q472 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q464 _ q469) q471 q62 :);
                                have q501 := (fun (q96 : 0 ≤ q6) => have q361 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q357 q360 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q6 1000000 999999 q96)) :);
                                have q378 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q377 q65 q96) :); have q379 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q363 q371 (HeckeWeil.Money.weakenEq _ _ q378) :);
                                have q394 := (q3 q93 q77 (HeckeWeil.Money.protectCut _ q377 q65 q96) q76 :); have q395 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q394) :);
                                have q396 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q389 (HeckeWeil.Money.payRight _ _ _ q385 _ q393) q395 :); have q411 := (HeckeWeil.Money.stepLL _ _ _ q396 (HeckeWeil.Money.payLe _ _ _ _ _ _ q403 q410 q80) :);
                                have q412 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q361 q379) q411 :); have q442 := (HeckeWeil.Money.protectCut _ q441 (HeckeWeil.Money.protectCut _ q377 q65 q96) :);
                                have q443 := (q12 q93 q89 q75 (HeckeWeil.Money.protectCut _ q377 q65 q96) :); have q444 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q5) _ (@HeckeWeil.Money.Bridge.dyadic _ q5 q60
                                (@HeckeWeil.Money.Bridge.right q5) 5) _ _ _ (HeckeWeil.Money.Bridge.right q14) q442 q443 :); have q445 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q432 _ q430)
                                (HeckeWeil.Money.payRight _ _ _ q432 _ q436) (HeckeWeil.Money.DB.logPosLe _ _ q444 q86) :); have q457 := (q15 q93 q89 q75 (HeckeWeil.Money.protectCut _ q377 q65 q96) :);
                                have q458 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q5) _ (@HeckeWeil.Money.Bridge.dyadic _ q5 q60 (@HeckeWeil.Money.Bridge.right q5) 6) _ _ _
                                (HeckeWeil.Money.Bridge.right q14) q442 q457 :); have q459 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q453 q455) (HeckeWeil.Money.payRight _ _ _ q452 _ q456) q458 :);
                                have q460 := (HeckeWeil.Money.stepLT _ _ _ q427 (HeckeWeil.Money.stepLT _ _ _ q445 q459) :); have q466 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q452 _ q461) q465
                                (@HeckeWeil.Money.Bridge.cmpLe _ q11 q130 (@HeckeWeil.Money.Bridge.right q11) _ q5 q60 (@HeckeWeil.Money.Bridge.right q5) q394 q63) :);
                                have q487 := (q16 q94 q92 q91 q90 q85 q82 q81 q74 q73 q72 q71 q70 q69 q67 q66 q64 (HeckeWeil.Money.DB.rpQ _ 1000000 999999 q96) q378 q84 q80 q68 (HeckeWeil.Money.DB.logPosLe _ _ q444 q86) q458 q62 :);
                                have q488 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                (HeckeWeil.Money.Bridge.dyadic _ _ _ q486 2) q95 q487 :); have q489 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q477 _ q476) q485 q488 :);
                                have q497 := (HeckeWeil.Money.stepLT _ _ _ q489 (HeckeWeil.Money.payLt _ _ _ _ _ _ q495 q496 q83) :); have q498 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q466 q472) q497 :);
                                have q499 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q346 q412) (HeckeWeil.Money.stepTT _ _ _ q460 q498) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q306 q499) :) :);
                                (HeckeWeil.Money.refuteLe _ _ q501 :)
                              let q508 := HeckeWeil.Money.scale 0 q6
                              let q509 := HeckeWeil.Money.scale 100 q11
                              let q510 := q509 + HeckeWeil.Money.scale 100 q10
                              let q511 := q8 + q508 + q510
                              have q512 := HeckeWeil.Money.payScale 1 1 q511 (q8 + q7 + q510) q6 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payRight 1 _ q7 q8 q6 (@HeckeWeil.Money.payLeaf 0 1 q6)))
                              let q513 := HeckeWeil.Money.scale 200 q5 + q508
                              have q514 := HeckeWeil.Money.payScale 1 100 q511 (q513 + q510) q5 (@HeckeWeil.Money.payLeft 100 _ _ q510 q5 (@HeckeWeil.Money.payLeft 100 q8 _ q508 q5 (@HeckeWeil.Money.payLeaf 100 100 q5)))
                              have q516 := HeckeWeil.Money.payRight _ _ _ q509 _ (HeckeWeil.Money.payLeaf 0 100 q10)
                              let q517 := HeckeWeil.Money.scale 0 q10
                              have q518 := HeckeWeil.Money.payLeft _ _ _ q517 _ (HeckeWeil.Money.payLeaf 100 100 q11)
                              let q520 := HeckeWeil.Money.scale 200 q11 + q517
                              have q521 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5) _ (HeckeWeil.Money.payLeaf 0 1 q6)
                              have q527 := fun (q503 : q7 = q8) (q504 : q10 = q11) (q505 : 0 < q6) (q506 : q5 ≤ q10) => have q515 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q512 q514 (HeckeWeil.Money.weakenEq _ _ q503) :);
                                have q519 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q513 _ q516) (HeckeWeil.Money.payRight _ _ _ q513 _ q518) (HeckeWeil.Money.weakenEq _ _ q504) :);
                                have q522 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q513 + q520)) (HeckeWeil.Money.payLeft _ _ _ q520 _ q521) q505 :); have q523 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (@HeckeWeil.Money.payLeft 100 _ _ _ q5 (@HeckeWeil.Money.payLeft 100 q8 _ q7 q5 (@HeckeWeil.Money.payLeaf 100 100 q5))) (@HeckeWeil.Money.payRight 100 _ q510 _ q10 q516) q506 :); have q526 := (fun
                                (q507 : q11 ≤ 0) => have q524 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q11 _ (@HeckeWeil.Money.payRight 100 _ q520 _ q11 q518) (@HeckeWeil.Money.payZero 100 _) q507) q523 :);
                                have q525 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q515 q519) (HeckeWeil.Money.stepTL _ _ _ q522 q524) :); (HeckeWeil.Money.crash _ q525 :) :); (HeckeWeil.Money.refuteLe _ _ q526 :)
                              let q533 := HeckeWeil.Money.scale 2500 q5
                              let q534 := HeckeWeil.Money.scale 25 q13
                              let q535 := HeckeWeil.Money.scale 25 q14 + q534
                              let q536 := q533 + q508 + q535
                              let q537 := HeckeWeil.Money.scale 17 q6
                              let q538 := q533 + q537 + q535
                              have q539 := HeckeWeil.Money.payScale 17 1 q536 q538 q6 (@HeckeWeil.Money.payLeft 17 _ _ _ q6 (@HeckeWeil.Money.payRight 17 q508 _ _ q6 (@HeckeWeil.Money.payLeaf 0 17 q6)))
                              let q540 := HeckeWeil.Money.scale 4200 q5 + q508 + q535
                              have q541 := HeckeWeil.Money.payScale 17 100 q536 q540 q5 (@HeckeWeil.Money.payLeft 1700 _ _ q535 q5 (@HeckeWeil.Money.payLeft 1700 q533 _ q508 q5 (@HeckeWeil.Money.payLeaf 2500 1700 q5)))
                              let q543 := HeckeWeil.Money.scale 1700 q5
                              let q544 := q543 + q508
                              have q545 := HeckeWeil.Money.payScale 25 100 (q544 + q535) q540 q5 (@HeckeWeil.Money.payLeft 2500 _ _ q535 q5 (@HeckeWeil.Money.payLeft 2500 _ _ q508 q5 (@HeckeWeil.Money.payLeaf 1700 2500 q5)))
                              have q547 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25 q14) _ (HeckeWeil.Money.payLeaf 25 25 q13)
                              have q548 := HeckeWeil.Money.payLeft _ _ _ q534 _ (HeckeWeil.Money.payLeaf 25 25 q14)
                              let q549 := HeckeWeil.Money.scale 50 q14 + q534
                              have q550 := HeckeWeil.Money.payRight 25 q535 q549 q544 q14 q548
                              have q552 := HeckeWeil.Money.payRight _ _ _ q543 _ (HeckeWeil.Money.payLeaf 0 17 q6)
                              have q554 := HeckeWeil.Money.payScale 25 32 (q543 + q537 + q535) q538 q5 (@HeckeWeil.Money.payLeft 800 _ _ q535 q5 (@HeckeWeil.Money.payLeft 800 q543 q533 q537 q5 (@HeckeWeil.Money.payLeaf 1700 800 q5)))
                              have q559 := fun (q528 : q7 = q8) (q529 : q13 = q8) (q530 : q13 ≤ q14) (q531 : 0 < q6) => have q542 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q539 q541 (HeckeWeil.Money.weakenEq _ _ q528) :);
                                have q546 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q545 (@HeckeWeil.Money.payRight 25 q535 _ q544 q13 (@HeckeWeil.Money.payRight 25 q534 _ _ q13 (@HeckeWeil.Money.payLeaf 25 25 q13)))
                                (HeckeWeil.Money.flipEq _ _ q529) :); have q551 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q544 _ q547) q550 q530 :); have q553 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                (HeckeWeil.Money.payZero 17 (q544 + q549)) (HeckeWeil.Money.payLeft _ _ _ q549 _ q552) q531 :); have q558 := (fun (q532 : q14 < HeckeWeil.Money.scale 32 q5) => have q555 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                (@HeckeWeil.Money.payRight 25 q535 q549 _ q14 q548) q554 q532 :); have q556 := (HeckeWeil.Money.stepLT _ _ _ q551 (HeckeWeil.Money.stepTT _ _ _ q553 q555) :); have q557 := (HeckeWeil.Money.stepLT _ _ _
                                (HeckeWeil.Money.stepLL _ _ _ q542 q546) q556 :); (HeckeWeil.Money.crash _ q557 :) :); (HeckeWeil.Money.refuteLt _ _ q558 :)
                              let q565 := HeckeWeil.Money.scale 9 q6
                              let q566 := q533 + q565 + q535
                              have q567 := HeckeWeil.Money.payScale 9 1 q536 q566 q6 (@HeckeWeil.Money.payLeft 9 _ _ q535 q6 (@HeckeWeil.Money.payRight 9 q508 _ q533 q6 (@HeckeWeil.Money.payLeaf 0 9 q6)))
                              let q568 := HeckeWeil.Money.scale 3400 q5 + q508 + q535
                              have q569 := HeckeWeil.Money.payScale 9 100 q536 q568 q5 (@HeckeWeil.Money.payLeft 900 _ _ q535 q5 (@HeckeWeil.Money.payLeft 900 q533 _ q508 q5 (@HeckeWeil.Money.payLeaf 2500 900 q5)))
                              let q571 := HeckeWeil.Money.scale 900 q5
                              let q572 := q571 + q508
                              have q573 := HeckeWeil.Money.payScale 25 100 (q572 + q535) q568 q5 (@HeckeWeil.Money.payLeft 2500 _ _ q535 q5 (@HeckeWeil.Money.payLeft 2500 _ _ q508 q5 (@HeckeWeil.Money.payLeaf 900 2500 q5)))
                              have q575 := HeckeWeil.Money.payRight _ _ _ q571 _ (HeckeWeil.Money.payLeaf 0 9 q6)
                              have q577 := HeckeWeil.Money.payScale 25 64 (q571 + q565 + q535) q566 q5 (@HeckeWeil.Money.payLeft 1600 _ _ q535 q5 (@HeckeWeil.Money.payLeft 1600 q571 q533 q565 q5 (@HeckeWeil.Money.payLeaf 900 1600 q5)))
                              have q582 := fun (q560 : q7 = q8) (q561 : q13 = q8) (q562 : q13 ≤ q14) (q563 : 0 < q6) => have q570 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q567 q569 (HeckeWeil.Money.weakenEq _ _ q560) :);
                                have q574 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q573 (@HeckeWeil.Money.payRight 25 q535 _ q572 q13 q547) (HeckeWeil.Money.flipEq _ _ q561) :); have q576 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                (HeckeWeil.Money.payZero 9 (q572 + q549)) (HeckeWeil.Money.payLeft _ _ _ q549 _ q575) q563 :); have q581 := (fun (q564 : q14 ≤ HeckeWeil.Money.scale 64 q5) => have q578 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (@HeckeWeil.Money.payRight 25 q535 q549 _ q14 q548) q577 q564 :); have q579 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 25 _ _ _ q13 q14 (@HeckeWeil.Money.payRight 25 q535 _ q572 q13 q547)
                                (@HeckeWeil.Money.payRight 25 q535 q549 q572 q14 q548) q562) (HeckeWeil.Money.stepTL _ _ _ q576 q578) :); have q580 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q570 q574) q579 :);
                                (HeckeWeil.Money.crash _ q580 :) :); (HeckeWeil.Money.refuteLe _ _ q581 :)
                              have q608 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 283584 q19) _ (HeckeWeil.Money.payLeaf 283584 283584 q20)
                              let q609 := HeckeWeil.Money.scale 850184832000000 q60
                              let q610 := HeckeWeil.Money.scale 850185682752000 q23
                              let q611 := q609 + q610
                              have q612 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 5957599086881084 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q611 _ q608)
                              let q613 := HeckeWeil.Money.scale 283584 q31
                              let q614 := HeckeWeil.Money.scale 283584 q22 + q613
                              let q615 := HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q614
                              let q616 := HeckeWeil.Money.scale 283584 q49
                              let q617 := q616 + HeckeWeil.Money.scale 283584 q50
                              let q618 := HeckeWeil.Money.scale 283584 q55
                              let q619 := HeckeWeil.Money.scale 283584 q54
                              let q620 := q618 + q619
                              let q621 := q617 + q620
                              let q622 := q615 + q621
                              let q623 := HeckeWeil.Money.scale 283584 q26
                              let q624 := HeckeWeil.Money.scale 283584 q38 + HeckeWeil.Money.scale 283584 (Real.log s)
                              let q625 := q623 + q624
                              let q626 := HeckeWeil.Money.scale 283584 q36
                              let q627 := HeckeWeil.Money.scale 283584 q40 + q626
                              let q628 := HeckeWeil.Money.scale 283584 q35
                              let q629 := HeckeWeil.Money.scale 283584 q30
                              let q630 := q627 + (q628 + q629)
                              let q631 := HeckeWeil.Money.scale 283584 q41
                              let q632 := HeckeWeil.Money.scale 283584 q44
                              let q633 := HeckeWeil.Money.scale 283584 q46
                              let q634 := q631 + (q632 + q633)
                              let q635 := HeckeWeil.Money.scale 850184832000000 q61
                              let q636 := HeckeWeil.Money.scale 850184832000000 q59
                              let q637 := q635 + q636
                              let q638 := q634 + (q637 + (HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                              let q639 := q625 + q630 + q638
                              have q640 := HeckeWeil.Money.payLeft _ _ _ q639 _ (HeckeWeil.Money.payLeft _ _ _ q622 _ q612)
                              have q641 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567168 q20) _ (HeckeWeil.Money.payLeaf 283584 283584 q19)
                              have q642 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 5957599086881084 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q611 _ q641)
                              have q643 := HeckeWeil.Money.payLeft _ _ _ q639 _ (HeckeWeil.Money.payLeft _ _ _ q622 _ q642)
                              let q645 := HeckeWeil.Money.scale 567168 q20 + HeckeWeil.Money.scale 567168 q19
                              have q646 := HeckeWeil.Money.payRight _ _ _ q645 _ (@HeckeWeil.Money.payRight 850752000 _ q610 q609 q23 (@HeckeWeil.Money.payLeaf 850184832000000 850752000 q23))
                              have q647 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 5957599086881084 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1))) _ q646
                              have q648 := HeckeWeil.Money.payLeft _ _ _ q639 _ (HeckeWeil.Money.payLeft _ _ _ q622 _ q647)
                              let q649 := HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 5957599086881084 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000
                                (Real.log 1)) + (q645 + (q609 + HeckeWeil.Money.scale 850184832000000 q23))
                              have q650 := HeckeWeil.Money.payScale 283584 3000 (q649 + q622 + q639) (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 5957599086881084 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + (q645 + q611) + q622 + q639) q23 q648
                              have q651 := HeckeWeil.Money.payLeft _ _ _ q613 _ (HeckeWeil.Money.payLeaf 283584 283584 q22)
                              have q652 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q651
                              have q653 := HeckeWeil.Money.payRight _ _ _ q649 _ (HeckeWeil.Money.payLeft _ _ _ q621 _ q652)
                              have q655 := HeckeWeil.Money.payLeft _ _ _ q638 _ (@HeckeWeil.Money.payLeft 283584 _ q625 q630 q26 (@HeckeWeil.Money.payLeft 283584 q166 q623 q624 q26 (@HeckeWeil.Money.payLeaf 0 283584 q26)))
                              let q656 := HeckeWeil.Money.scale 567168 q22
                              let q657 := q656 + q613
                              let q658 := HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q657 + q621
                              let q659 := q649 + q658
                              have q660 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 5957599086881084 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 567168 _ _ q645 q23 (@HeckeWeil.Money.payRight 567168 _ _ q609 q23
                                (@HeckeWeil.Money.payLeaf 850184832000000 567168 q23)))
                              let q661 := q166 + q624
                              let q662 := q661 + q630 + q638
                              have q663 := HeckeWeil.Money.payLeft _ _ _ q662 _ (HeckeWeil.Money.payLeft _ _ _ q658 _ q660)
                              let q664 := q609 + HeckeWeil.Money.scale 850184832567168 q23
                              let q665 := q645 + q664
                              let q666 := HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 5957599086881084 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + q665
                              have q667 := HeckeWeil.Money.payScale 283584 2 (q659 + q662) (q666 + q658 + q662) q23 q663
                              have q670 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 283584 q613 _ q656 q31
                                (@HeckeWeil.Money.payLeaf 283584 283584 q31))
                              have q671 := HeckeWeil.Money.payRight _ _ _ q666 _ (HeckeWeil.Money.payLeft _ _ _ q621 _ q670)
                              have q672 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q662 _ q671)
                              have q673 := HeckeWeil.Money.payRight _ _ _ q661 _ (@HeckeWeil.Money.payRight 283584 _ _ q627 q30 (@HeckeWeil.Money.payRight 283584 q629 _ q628 q30 (@HeckeWeil.Money.payLeaf 283584 283584 q30)))
                              let q674 := q656 + HeckeWeil.Money.scale 567168 q31
                              let q675 := HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q674 + q621
                              have q676 := HeckeWeil.Money.payRight _ _ _ (q666 + q675) _ (HeckeWeil.Money.payLeft _ _ _ q638 _ q673)
                              have q678 := HeckeWeil.Money.payLeaf 0 850184832000000 (Real.log 1)
                              have q679 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5957599086881084 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q678
                              have q680 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1) _ q679
                              have q681 := HeckeWeil.Money.payLeft _ _ _ q675 _ (HeckeWeil.Money.payLeft _ _ _ q665 _ q680)
                              let q682 := HeckeWeil.Money.scale 567168 q30
                              let q683 := q661 + (q627 + (q628 + q682))
                              let q684 := q683 + q638
                              have q686 := HeckeWeil.Money.payLeaf 0 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                              have q687 := HeckeWeil.Money.payLeft _ _ _ q621 _ (HeckeWeil.Money.payLeft _ _ _ q674 _ q686)
                              let q688 := HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 5957599086881084 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + q665
                              have q689 := HeckeWeil.Money.payLeft _ _ _ q684 _ (HeckeWeil.Money.payRight _ _ _ q688 _ q687)
                              have q690 := HeckeWeil.Money.payLeaf 850184832000000 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                              have q691 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q690
                              have q692 := HeckeWeil.Money.payRight _ _ _ q634 _ (HeckeWeil.Money.payRight _ _ _ q637 _ q691)
                              let q693 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q674
                              let q694 := q693 + q621
                              let q695 := q688 + q694
                              have q696 := HeckeWeil.Money.payRight _ _ _ q695 _ (HeckeWeil.Money.payRight _ _ _ q683 _ q692)
                              let q697 := q637 + (HeckeWeil.Money.scale 1700369664000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                              let q698 := q634 + q697
                              let q699 := q683 + q698
                              let q700 := q695 + q699
                              have q701 := HeckeWeil.Money.payScale 850184832000000 1 (q695 + q684) q700 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q696
                              have q702 := HeckeWeil.Money.payLeaf 850184832000000 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                              have q703 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700369664000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q702
                              have q704 := HeckeWeil.Money.payRight _ _ _ q634 _ (HeckeWeil.Money.payRight _ _ _ q637 _ q703)
                              have q705 := HeckeWeil.Money.payRight _ _ _ q695 _ (HeckeWeil.Money.payRight _ _ _ q683 _ q704)
                              have q708 := HeckeWeil.Money.payLeaf 5957599086881084 1700369664000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q709 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ q708
                              have q710 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1) _ q709
                              have q711 := HeckeWeil.Money.payLeft _ _ _ q694 _ (HeckeWeil.Money.payLeft _ _ _ q665 _ q710)
                              have q712 := HeckeWeil.Money.payScale 850184832000000 2 q700 (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968750881084 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + q665 + q694 + q699) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q699 _ q711)
                              have q713 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7657968750881084 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q678
                              have q714 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1) _ q713
                              have q715 := HeckeWeil.Money.payLeft _ _ _ q694 _ (HeckeWeil.Money.payLeft _ _ _ q665 _ q714)
                              have q716 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q712 (HeckeWeil.Money.payLeft _ _ _ q699 _ q715)
                              have q718 := HeckeWeil.Money.payRight _ _ _ q661 _ (@HeckeWeil.Money.payRight 283584 _ _ q627 q35 (@HeckeWeil.Money.payLeft 283584 q252 q628 q682 q35 (@HeckeWeil.Money.payLeaf 0 283584 q35)))
                              have q719 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968750881084 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + q665 + q694) _ (HeckeWeil.Money.payLeft _ _ _ q698 _ q718)
                              have q720 := HeckeWeil.Money.payLeaf 7657968750881084 283584 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q721 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log 1)) _ q720
                              have q722 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1) _ q721
                              have q723 := HeckeWeil.Money.payLeft _ _ _ q694 _ (HeckeWeil.Money.payLeft _ _ _ q665 _ q722)
                              let q724 := q252 + q682
                              let q725 := q627 + q724
                              have q726 := HeckeWeil.Money.payLeft _ _ _ (q661 + q725 + q698) _ q723
                              have q727 := HeckeWeil.Money.payRight _ _ _ q661 _ (@HeckeWeil.Money.payLeft 283584 q627 _ q724 q36 (@HeckeWeil.Money.payRight 283584 q626 _ _ q36 (@HeckeWeil.Money.payLeaf 283584 283584 q36)))
                              let q728 := HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + q665 + q694
                              have q729 := HeckeWeil.Money.payRight _ _ _ q728 _ (HeckeWeil.Money.payLeft _ _ _ q698 _ q727)
                              have q731 := HeckeWeil.Money.payLeft _ _ _ q624 _ (HeckeWeil.Money.payLeaf 0 283584 q26)
                              have q732 := HeckeWeil.Money.payLeft _ _ _ q698 _ (HeckeWeil.Money.payLeft _ _ _ q725 _ q731)
                              have q733 := HeckeWeil.Money.payLeft _ _ _ q725 _ (@HeckeWeil.Money.payRight 283584 q624 _ q623 q38 (@HeckeWeil.Money.payLeft 283584 _ _ _ q38 (@HeckeWeil.Money.payLeaf 283584 283584 q38)))
                              have q734 := HeckeWeil.Money.payRight _ _ _ q728 _ (HeckeWeil.Money.payLeft _ _ _ q698 _ q733)
                              have q735 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q728 _ q732) q734
                              have q738 := HeckeWeil.Money.payLeft _ _ _ q725 _ (@HeckeWeil.Money.payRight 283584 q624 _ q623 _ (@HeckeWeil.Money.payRight 283584 _ _ _ _ (@HeckeWeil.Money.payLeaf 283584 283584 _)))
                              have q739 := HeckeWeil.Money.payRight _ _ _ q728 _ (HeckeWeil.Money.payLeft _ _ _ q698 _ q738)
                              let q740 := q623 + (HeckeWeil.Money.scale 283584 q38 + HeckeWeil.Money.scale 567168 (Real.log s))
                              have q741 := HeckeWeil.Money.payRight _ _ _ q740 _ (@HeckeWeil.Money.payLeft 283584 q627 _ q724 q40 (@HeckeWeil.Money.payLeft 283584 _ _ q626 q40 (@HeckeWeil.Money.payLeaf 283584 283584 q40)))
                              have q742 := HeckeWeil.Money.payRight _ _ _ q728 _ (HeckeWeil.Money.payLeft _ _ _ q698 _ q741)
                              have q744 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 283584 _ q645 q664 q20 (@HeckeWeil.Money.payLeft 283584 _ _ _ q20
                                (HeckeWeil.Money.payLeaf 283584 283584 q20)))
                              have q745 := HeckeWeil.Money.payLeft _ _ _ (q740 + (HeckeWeil.Money.scale 567168 q40 + q626 + q724) + q698) _ (HeckeWeil.Money.payLeft _ _ _ q694 _ q744)
                              have q746 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 283584 _ _ _ q40 (HeckeWeil.Money.payLeft _ _ _ q698 _ q741)) q745
                              have q747 := HeckeWeil.Money.payRight _ _ _ (q740 + q725) _ (@HeckeWeil.Money.payLeft 283584 q634 _ q697 q41 (@HeckeWeil.Money.payLeft 283584 q631 _ _ q41 (@HeckeWeil.Money.payLeaf 283584 283584 q41)))
                              let q748 := HeckeWeil.Money.scale 283584 q20
                              let q749 := HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000
                                (Real.log 1)) + (q748 + HeckeWeil.Money.scale 567168 q19 + q664)
                              let q750 := q749 + q694
                              have q752 := HeckeWeil.Money.payLeft _ _ _ q633 _ (HeckeWeil.Money.payLeaf 283584 283584 q44)
                              have q753 := HeckeWeil.Money.payLeft _ _ _ q697 _ (HeckeWeil.Money.payRight _ _ _ q631 _ q752)
                              have q754 := HeckeWeil.Money.payRight _ _ _ (q625 + q725) _ q753
                              have q758 := HeckeWeil.Money.payRight _ _ _ q625 _ (@HeckeWeil.Money.payRight 283584 _ q724 q627 q30 (@HeckeWeil.Money.payRight 283584 q629 q682 q252 q30 (@HeckeWeil.Money.payLeaf 283584 283584 q30)))
                              have q759 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payLeft _ _ _ q698 _ q758)
                              have q760 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q759 (HeckeWeil.Money.payRight _ _ _ q750 _ q754)
                              have q761 := HeckeWeil.Money.payLeft _ _ _ q697 _ (@HeckeWeil.Money.payRight 283584 _ _ q631 q46 (@HeckeWeil.Money.payRight 283584 q633 _ q632 q46 (@HeckeWeil.Money.payLeaf 283584 283584 q46)))
                              let q762 := q625 + (q627 + (q252 + q629))
                              have q763 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payRight _ _ _ q762 _ q761)
                              have q765 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 283584 q613 _ q656 q31
                                (@HeckeWeil.Money.payLeaf 283584 283584 q31))
                              let q766 := q616 + q308
                              have q767 := HeckeWeil.Money.payLeft _ _ _ (q766 + q620) _ q765
                              let q768 := q631 + (q632 + HeckeWeil.Money.scale 567168 q46)
                              let q769 := q762 + (q768 + q697)
                              have q770 := HeckeWeil.Money.payLeft _ _ _ q769 _ (HeckeWeil.Money.payRight _ _ _ q749 _ q767)
                              have q771 := HeckeWeil.Money.payRight _ _ _ q616 _ (HeckeWeil.Money.payLeaf 0 283584 q50)
                              have q772 := HeckeWeil.Money.payRight _ _ _ q693 _ (HeckeWeil.Money.payLeft _ _ _ q620 _ q771)
                              have q773 := HeckeWeil.Money.payLeft _ _ _ q769 _ (HeckeWeil.Money.payRight _ _ _ q749 _ q772)
                              let q774 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q657
                              have q775 := HeckeWeil.Money.payRight _ _ _ q774 _ (@HeckeWeil.Money.payLeft 283584 q766 _ q620 q49 (@HeckeWeil.Money.payLeft 283584 q616 _ q308 q49 (@HeckeWeil.Money.payLeaf 283584 283584 q49)))
                              have q776 := HeckeWeil.Money.payLeft _ _ _ q769 _ (HeckeWeil.Money.payRight _ _ _ q749 _ q775)
                              have q778 := HeckeWeil.Money.payRight _ _ _ q748 _ (HeckeWeil.Money.payLeaf 283584 283584 q19)
                              have q779 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q778)
                              let q780 := HeckeWeil.Money.scale 567168 q49 + q308
                              have q781 := HeckeWeil.Money.payLeft _ _ _ (q774 + (q780 + (q324 + q619))) _ q779
                              have q782 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payLeaf 0 283584 q55)
                              have q783 := HeckeWeil.Money.payRight _ _ _ q774 _ (HeckeWeil.Money.payRight _ _ _ q780 _ q782)
                              have q784 := HeckeWeil.Money.payLeft _ _ _ q769 _ (HeckeWeil.Money.payRight _ _ _ q749 _ q783)
                              have q785 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q769 _ q781) q784
                              have q786 := HeckeWeil.Money.payRight _ _ _ q780 _ (@HeckeWeil.Money.payRight 283584 q619 _ q324 q54 (@HeckeWeil.Money.payLeaf 283584 283584 q54))
                              let q787 := q748 + HeckeWeil.Money.scale 283584 q19
                              let q788 := HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + (q787 + q664)
                              have q789 := HeckeWeil.Money.payRight _ _ _ q788 _ (HeckeWeil.Money.payRight _ _ _ q774 _ q786)
                              have q792 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q651
                              let q793 := HeckeWeil.Money.scale 567168 q54
                              let q794 := q324 + q793
                              have q795 := HeckeWeil.Money.payLeft _ _ _ (q766 + q794) _ q792
                              have q796 := HeckeWeil.Money.payLeft _ _ _ q769 _ (HeckeWeil.Money.payRight _ _ _ q788 _ q795)
                              have q797 := HeckeWeil.Money.payLeft _ _ _ q794 _ (@HeckeWeil.Money.payLeft 283584 q616 _ q308 q49 (@HeckeWeil.Money.payLeaf 283584 283584 q49))
                              have q798 := HeckeWeil.Money.payRight 283584 (q766 + q794) (q780 + q794) q774 q49 q797
                              have q799 := HeckeWeil.Money.payLeft _ _ _ q769 _ (HeckeWeil.Money.payRight _ _ _ q788 _ q798)
                              let q800 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q614
                              have q801 := HeckeWeil.Money.payRight _ _ _ q800 _ (@HeckeWeil.Money.payRight 283584 q794 _ q766 q55 (@HeckeWeil.Money.payLeft 283584 q324 q618 q793 q55 (HeckeWeil.Money.payLeaf 0 283584 q55)))
                              have q802 := HeckeWeil.Money.payLeft _ _ _ q769 _ (HeckeWeil.Money.payRight _ _ _ q788 _ q801)
                              have q804 := HeckeWeil.Money.payRight _ _ _ q635 _ (HeckeWeil.Money.payLeaf 0 850184832000000 q59)
                              have q805 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1700369664000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))) _ q804
                              have q806 := HeckeWeil.Money.payRight _ _ _ q762 _ (HeckeWeil.Money.payRight _ _ _ q768 _ q805)
                              let q807 := q618 + q793
                              let q808 := q766 + q807
                              let q809 := q800 + q808
                              let q810 := q788 + q809
                              let q811 := q635 + q352
                              let q812 := q762 + (q768 + (q811 + (HeckeWeil.Money.scale 1700369664000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                              let q813 := q810 + q812
                              have q814 := HeckeWeil.Money.payScale 850184832 1000000 q813 (q810 + q769) q59 (HeckeWeil.Money.payRight _ _ _ q810 _ q806)
                              have q815 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 850185682184832 q664 _ q787 q23 (@HeckeWeil.Money.payRight 850185682184832 _ _ q609 q23
                                (@HeckeWeil.Money.payLeaf 850184832567168 850185682184832 q23)))
                              have q816 := HeckeWeil.Money.payLeft _ _ _ q812 _ (HeckeWeil.Money.payLeft _ _ _ q809 _ q815)
                              have q817 := HeckeWeil.Money.payScale 850184832 1000001 q813 (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + (q787 + (q609 + HeckeWeil.Money.scale 1700370514752000 q23)) + q809 + q812) q23 q816
                              have q819 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 850184832000000 q611 _ q787 q23
                                (@HeckeWeil.Money.payRight 850184832000000 q610 _ q609 q23 (@HeckeWeil.Money.payLeaf 850185682752000 850184832000000 q23)))
                              have q820 := HeckeWeil.Money.payLeft _ _ _ q812 _ (HeckeWeil.Money.payLeft _ _ _ q809 _ q819)
                              have q821 := HeckeWeil.Money.payLeft _ _ _ q808 _ (HeckeWeil.Money.payLeft _ _ _ q614 _ q686)
                              let q822 := q787 + q611
                              have q823 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + q822) _ q821
                              have q824 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 850184832000000 q611 _ q787 q60
                                (@HeckeWeil.Money.payLeft 850184832000000 q609 _ q610 q60 (@HeckeWeil.Money.payLeaf 850184832000000 850184832000000 q60)))
                              let q825 := q615 + q808
                              have q826 := HeckeWeil.Money.payLeft _ _ _ q812 _ (HeckeWeil.Money.payLeft _ _ _ q825 _ q824)
                              have q827 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q812 _ q823) q826
                              have q830 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7657968751164668 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) _
                                (HeckeWeil.Money.payLeaf 0 214122523720271 1)
                              let q831 := q787 + (HeckeWeil.Money.scale 1700369664000000 q60 + q610)
                              have q832 := HeckeWeil.Money.payLeft _ _ _ q825 _ (HeckeWeil.Money.payLeft _ _ _ q831 _ q830)
                              let q833 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + q831 + q825 + q812
                              have q834 := HeckeWeil.Money.payScale 30893453141 6931 q833 (HeckeWeil.Money.scale 214122523720271 1 + (HeckeWeil.Money.scale 7657968751164668 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + q831 + q825 + q812) 1 (HeckeWeil.Money.payLeft _ _ _ q812 _ q832)
                              have q835 := HeckeWeil.Money.payLeaf 7657968751164668 308934531410000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q836 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log 1)) _ q835
                              have q837 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q836
                              have q838 := HeckeWeil.Money.payLeft _ _ _ q825 _ (HeckeWeil.Money.payLeft _ _ _ q831 _ q837)
                              let q839 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 7966903282574668 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + q831 + q825
                              let q840 := q839 + q812
                              have q841 := HeckeWeil.Money.payScale 30893453141 10000 q833 q840 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q812 _ q838)
                              have q842 := HeckeWeil.Money.payRight _ _ _ q839 _ (@HeckeWeil.Money.payRight 850184832000000 _ _ q762 _ (@HeckeWeil.Money.payRight 850184832000000 _ _ q768 _
                                (@HeckeWeil.Money.payRight 850184832000000 _ _ q811 _ q691)))
                              let q843 := q811 + (HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                              let q844 := q762 + (q768 + q843)
                              let q845 := q839 + q844
                              have q846 := HeckeWeil.Money.payScale 207564656250 4096 q845 q840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q842
                              have q847 := HeckeWeil.Money.payLeaf 7966903282574668 3948294891187500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q848 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log 1)) _ q847
                              have q849 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q848
                              have q850 := HeckeWeil.Money.payLeft _ _ _ q825 _ (HeckeWeil.Money.payLeft _ _ _ q831 _ q849)
                              let q851 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 11915198173762168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + q831
                              let q852 := q851 + q825
                              have q853 := HeckeWeil.Money.payScale 207564656250 19022 q845 (q852 + q844) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q844 _ q850)
                              have q854 := HeckeWeil.Money.payLeft _ _ _ q843 _ (@HeckeWeil.Money.payRight 283584 _ _ q631 q46 (@HeckeWeil.Money.payRight 283584 q633 _ q632 q46 (@HeckeWeil.Money.payLeaf 283584 283584 q46)))
                              have q855 := HeckeWeil.Money.payRight _ _ _ q852 _ (HeckeWeil.Money.payRight _ _ _ q762 _ q854)
                              have q856 := HeckeWeil.Money.payLeft _ _ _ (q762 + (q634 + q843)) _ (@HeckeWeil.Money.payRight 283584 q825 _ q851 q50 (@HeckeWeil.Money.payRight 283584 q808 _ q615 q50
                                (@HeckeWeil.Money.payLeft 283584 q766 q617 q807 q50 q771)))
                              have q859 := HeckeWeil.Money.payLeft _ _ _ q352 _ (HeckeWeil.Money.payLeaf 0 850184832000000 q61)
                              have q860 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))) _ q859
                              have q861 := HeckeWeil.Money.payRight _ _ _ q762 _ (HeckeWeil.Money.payRight _ _ _ q634 _ q860)
                              let q862 := q615 + (q617 + q807)
                              let q863 := q851 + q862
                              have q864 := HeckeWeil.Money.payRight _ _ _ q434 _ (HeckeWeil.Money.payLeaf 0 850184832000000 q59)
                              have q865 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))) _ q864
                              have q866 := HeckeWeil.Money.payRight _ _ _ q762 _ (HeckeWeil.Money.payRight _ _ _ q634 _ q865)
                              have q868 := HeckeWeil.Money.payLeaf 6814089181762168 5101108992000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q869 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log 1)) _ q868
                              have q870 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q869
                              have q871 := HeckeWeil.Money.payLeft _ _ _ q862 _ (HeckeWeil.Money.payLeft _ _ _ q822 _ q870)
                              let q872 := q762 + (q634 + (q434 + q636 + (HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0)))))
                              let q873 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 6814089181762168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + q822
                              let q874 := q873 + q862
                              have q875 := HeckeWeil.Money.payScale 850184832000000 6 (q874 + q872) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 11915198173762168 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) + q822 + q862 + q872) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q872 _ q871)
                              have q876 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 11915198173762168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000
                                (Real.log 1))) _ (@HeckeWeil.Money.payRight 850184832000000 q611 _ q787 q60 (@HeckeWeil.Money.payLeft 850184832000000 q609 _ q610 q60 (@HeckeWeil.Money.payLeaf 850184832000000 850184832000000 q60)))
                              have q877 := HeckeWeil.Money.payLeft _ _ _ q872 _ (HeckeWeil.Money.payLeft _ _ _ q862 _ q876)
                              have q878 := HeckeWeil.Money.payLeft _ _ _ q636 _ (HeckeWeil.Money.payLeaf 0 850184832000000 q61)
                              have q879 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))) _ q878
                              have q880 := HeckeWeil.Money.payRight _ _ _ q762 _ (HeckeWeil.Money.payRight _ _ _ q634 _ q879)
                              have q882 := HeckeWeil.Money.payRight _ _ _ q618 _ (HeckeWeil.Money.payLeaf 283584 283584 q54)
                              have q883 := HeckeWeil.Money.payRight _ _ _ q615 _ (HeckeWeil.Money.payRight _ _ _ q617 _ q882)
                              have q884 := HeckeWeil.Money.payLeft _ _ _ (q762 + q638) _ (HeckeWeil.Money.payRight _ _ _ q873 _ q883)
                              have q885 := HeckeWeil.Money.payRight _ _ _ q625 _ (@HeckeWeil.Money.payRight 283584 _ _ q627 q35 (@HeckeWeil.Money.payLeft 283584 q252 q628 q629 q35 (@HeckeWeil.Money.payLeaf 0 283584 q35)))
                              let q886 := q873 + q622
                              have q887 := HeckeWeil.Money.payRight _ _ _ q886 _ (HeckeWeil.Money.payLeft _ _ _ q638 _ q885)
                              have q888 := HeckeWeil.Money.payLeaf 5957599086881084 856490094881084 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q889 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850184832000000 (Real.log 1)) _ q888
                              have q890 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q889
                              have q891 := HeckeWeil.Money.payLeft _ _ _ q622 _ (HeckeWeil.Money.payLeft _ _ _ q822 _ q890)
                              have q892 := HeckeWeil.Money.payScale 214122523720271 4 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 5957599086881084 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000
                                (Real.log 1)) + q822 + q622 + q639) (q886 + q639) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q639 _ q891)
                              have q893 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5957599086881084 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850184832000000 (Real.log 1)) _
                                (HeckeWeil.Money.payLeaf 0 214122523720271 1)
                              have q894 := HeckeWeil.Money.payLeft _ _ _ q622 _ (HeckeWeil.Money.payLeft _ _ _ q822 _ q893)
                              have q901 := fun (q583 : q19 = -q20) (q584 : q22 = q24) (q585 : q26 = q27) (q586 : q30 = -q31) (q587 : Real.log 1 = 0) (q588 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q589 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q590 : q35 = q37) (q591 : q36 = q39) (q592 : q38 = Real.log s + q40) (q593 : q41 = q42) (q594 : q44 = q45) (q595 : q46 = q47) (q596 : q49 = q51)
                                (q597 : q54 = q56) (q598 : q55 = q57) (q599 : HeckeWeil.Money.scale 1000000 q59 = HeckeWeil.Money.scale 1000001 q23) (q600 : q23 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q60)
                                (q601 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q602 : HeckeWeil.Money.scale 4096 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q603 : q46 ≤ q50) (q604 : q61 ≤ q59) (q605 : HeckeWeil.Money.scale 6 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + q60 < q61) (q606 : q54 ≤ q35) => have q644 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q640) q643 (HeckeWeil.Money.flipEq _ _ q583) :);
                                have q654 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q650 (HeckeWeil.Money.payLeft _ _ _ q639 _ q653) (HeckeWeil.Money.flipEq _ _ q584) :); have q668 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (HeckeWeil.Money.payRight _ _ _ q659 _ q655) q667 (HeckeWeil.Money.weakenEq _ _ q585) :); have q669 := (HeckeWeil.Money.stepLL _ _ _ q644 (HeckeWeil.Money.stepLL _ _ _ q654 q668) :);
                                have q677 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q672 q676 (HeckeWeil.Money.flipEq _ _ q586) :); have q685 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q684 _ q681)
                                (@HeckeWeil.Money.payZero 850184832000000 _) (HeckeWeil.Money.weakenEq _ _ q587) :); have q706 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q689 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q701 q705)
                                (@HeckeWeil.Money.weakenEq _ _ q588) :); have q707 := (HeckeWeil.Money.stepLL _ _ _ q677 (HeckeWeil.Money.stepLL _ _ _ q685 q706) :); have q717 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q705 q716
                                (@HeckeWeil.Money.weakenEq _ _ q589) :); have q730 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q719 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q726 q729) (HeckeWeil.Money.weakenEq _ _ q590) :);
                                have q736 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q729 q735 (HeckeWeil.Money.weakenEq _ _ q591) :); have q737 := (HeckeWeil.Money.stepLL _ _ _ q717 (HeckeWeil.Money.stepLL _ _ _ q730 q736) :);
                                have q743 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q734 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q739 q742) (HeckeWeil.Money.weakenEq _ _ q592) :); have q751 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q746
                                (HeckeWeil.Money.payRight _ _ _ q750 _ q747) (HeckeWeil.Money.flipEq _ _ q593) :); have q755 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 283584 _ _ _ _ q41
                                (@HeckeWeil.Money.payRight 283584 _ _ q750 _ (HeckeWeil.Money.payLeft _ _ _ q698 _ q738)) (HeckeWeil.Money.payRight _ _ _ q750 _ q747)) (HeckeWeil.Money.payRight _ _ _ q750 _ q754)
                                (HeckeWeil.Money.flipEq _ _ q594) :); have q756 := (HeckeWeil.Money.stepLL _ _ _ q743 (HeckeWeil.Money.stepLL _ _ _ q751 q755) :); have q757 := (HeckeWeil.Money.stepLL _ _ _
                                (HeckeWeil.Money.stepLL _ _ _ q669 q707) (HeckeWeil.Money.stepLL _ _ _ q737 q756) :); have q764 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q760 q763 (HeckeWeil.Money.flipEq _ _ q595) :);
                                have q777 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q770 q773) q776 (HeckeWeil.Money.flipEq _ _ q596) :); have q790 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q785
                                (HeckeWeil.Money.payLeft _ _ _ q769 _ q789) (HeckeWeil.Money.flipEq _ _ q597) :); have q791 := (HeckeWeil.Money.stepLL _ _ _ q764 (HeckeWeil.Money.stepLL _ _ _ q777 q790) :);
                                have q803 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q796 q799) q802 (HeckeWeil.Money.flipEq _ _ q598) :); have q818 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q814 q817
                                (@HeckeWeil.Money.weakenEq _ _ q599) :); have q828 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q820 q827 (@HeckeWeil.Money.weakenEq q23 _ q600) :); have q829 := (HeckeWeil.Money.stepLL _ _ _ q803
                                (HeckeWeil.Money.stepLL _ _ _ q818 q828) :); have q857 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q846 q853 q602) (HeckeWeil.Money.payLe _ _ _ _ _ _ q855 q856 q603) :);
                                have q858 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q834 q841 q601) q857 :); have q867 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q863 _ q861)
                                (HeckeWeil.Money.payRight _ _ _ q863 _ q866) q604 :); have q881 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q875 q877) (HeckeWeil.Money.payRight _ _ _ q874 _ q880) q605 :);
                                have q900 := (fun (q607 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q895 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q892
                                (HeckeWeil.Money.payLeft _ _ _ q639 _ q894) q607 :); have q896 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q884 q887 q606) q895 :); have q897 := (HeckeWeil.Money.stepTT _ _ _
                                (HeckeWeil.Money.stepLT _ _ _ q867 q881) q896 :); have q898 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q791 q829) (HeckeWeil.Money.stepTT _ _ _ q858 q897) :); (HeckeWeil.Money.crash _
                                (HeckeWeil.Money.stepLT _ _ _ q757 q898) :) :); (HeckeWeil.Money.refuteLt _ _ q900 :)
                              have q902 := HeckeWeil.Money.DB.rpPos _ q9 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q903 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q9 q9 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q9)))
                              have q904 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q903
                              have q905 := HeckeWeil.Money.Translate.yes _ _ q904 (Param.r_eq u.base)
                              have q906 := HeckeWeil.Money.stepTL _ _ _ q902 (HeckeWeil.Money.flipEq _ _ q905)
                              have q907 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q4 99))
                              have q908 := HeckeWeil.Money.Translate.r_le _ _ _ _ q907 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                              have q909 := HeckeWeil.Money.Translate.yes _ _ q908 (@And.left _ _ (@ParamV.P_bounds u))
                              have q910 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q906) q909
                              have q911 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q17) (HeckeWeil.Money.DB.evenPos _ 20000000 q910)
                              have q918 := fun (q914 : q6 ≤ 0) => have q917 := (fun (q915 : 0 < q5) => have q916 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q5) q915 :); (HeckeWeil.Money.absurdLt _ _ q916 q914 :) :);
                                (HeckeWeil.Money.refuteLt _ _ q917 :)
                              have q921 := fun (q912 : 0 < q5) => have q920 := (fun (q913 : q6 ≤ 0) => HeckeWeil.Money.badPair _ _ q912 (HeckeWeil.Money.protectCut _ q918 q913) :); (HeckeWeil.Money.refuteLe _ _ q920 :)
                              have q930 := fun (q922 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q923 : HeckeWeil.Money.scale 10000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q925 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q922 :);
                                have q926 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q923 :); have q929 := (fun (q924 : Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q927 := (HeckeWeil.Money.stepTL _ _ _ q926 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q924) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q925 q927) :) :); (HeckeWeil.Money.refuteLe _ _ q929 :)
                              have q931 := HeckeWeil.Money.protectCut _ q930 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                              have q932 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                              have q933 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                              have q934 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q933
                              have q935 := HeckeWeil.Money.NormLemma.tr _ _ _ q934 (@HeckeWeil.Money.NormLemma.ti1' _)
                              have q936 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q935
                              have q937 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q936) (HeckeWeil.Money.NormLemma.rr q9)
                              have q938 := HeckeWeil.Money.Translate.yes _ _ q937 (Param.t_big u.base)
                              have q939 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q938
                              have q943 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q10) _ (HeckeWeil.Money.payLeaf 0 1 q11)
                              have q944 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q943
                              have q945 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q11) _ (HeckeWeil.Money.payLeaf 1 1 q10)
                              have q946 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q945
                              have q951 := fun (q940 : q10 = q11) (q941 : q10 ≤ q5) => have q947 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q944 q946 (HeckeWeil.Money.flipEq _ _ q940) :); have q950 := (fun (q942 : q5 < q11) =>
                                have q948 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q10 q5 q946 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q941) (@HeckeWeil.Money.payLt 0 _ _ _ q5 q11
                                (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q944 q942) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q947 q948) :) :); (HeckeWeil.Money.refuteLt _ _ q950 :)
                              have q952 := HeckeWeil.Money.NormLemma.ticomm q9 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q953 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q954 := HeckeWeil.Money.DB.logPosLe _ _ q902 (HeckeWeil.Money.flipEq _ _ q905)
                              have q955 := HeckeWeil.Money.protectCut _ q951 (HeckeWeil.Money.DB.rpLog _ _ _ q952 q953) q954
                              have q956 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q11) _ _ _ (HeckeWeil.Money.Bridge.right q5) (HeckeWeil.Money.DB.mulPP _ _ q931 q939) q955
                              have q957 := HeckeWeil.Money.DB.evenPos _ 3000 (HeckeWeil.Money.protectCut _ q921 q956)
                              have q958 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
                              have q959 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
                              have q960 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
                              have q961 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q958 (HeckeWeil.Money.NormLemma.tr _ _ _ q959 q960)
                              have q962 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q961
                              have q963 := HeckeWeil.Money.Translate.yes _ _ q962 (ParamV.D_real u)
                              have q964 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 200000000 q910) (HeckeWeil.Money.flipEq _ _ q963)
                              have q965 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q28) (HeckeWeil.Money.DB.evenPos _ 2 q964)
                              have q971 := fun (q966 : 0 < q32) (q967 : 0 ≤ s) => have q970 := (fun (q968 : @LE.le ℝ _ (Nat.cast qi1) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q967 q968) q966 :);
                                (HeckeWeil.Money.refuteLe _ _ q970 :)
                              have q977 := fun (q972 : 0 < q33) (q973 : 0 ≤ q25) => have q976 := (fun (q974 : q32 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q973 q974) q972 :); (HeckeWeil.Money.refuteLe _ _ q976 :)
                              have q982 := fun (q978 : 0 < q34) => have q981 := (fun (q979 : q33 ≤ 0) => have q980 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q33) q979 :); (HeckeWeil.Money.absurdLe _ _ q980 q978 :) :);
                                (HeckeWeil.Money.refuteLe _ _ q981 :)
                              have q983 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q17) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 10000000)
                              have q984 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
                              have q985 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q2 1) q984
                              have q986 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q6 1500) q985
                              have q987 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 1)
                              have q988 := HeckeWeil.Money.NormLemma.tr _ _ _ q987 (HeckeWeil.Money.NormLemma.rpnat q2 1)
                              have q989 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q2 2) q988
                              have q990 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j)) q989
                              have q991 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) q28
                              have q992 := HeckeWeil.Money.Translate.rpowN (ParamV.L u) 3000
                              have q993 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q6 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _)) (HeckeWeil.Money.NormLemma.qp_nat 2999)
                              have q994 := HeckeWeil.Money.NormLemma.tr _ _ _ q993 (HeckeWeil.Money.NormLemma.rpnat q6 2999)
                              have q995 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3000)))) _ q992 q994
                              have q996 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q990 q991) q995
                              have q997 := HeckeWeil.Money.NormLemma.tr _ _ _ q996 (HeckeWeil.Money.NormLemma.ticomm q48 q21)
                              have q998 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.C
                              have q999 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 19999999)
                              have q1000 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 19999999
                              have q1001 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 20000000)))) _ q998 (HeckeWeil.Money.NormLemma.tr _ _ _ q999 q1000)
                              have q1002 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q997 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1001)
                              have q1003 := HeckeWeil.Money.NormLemma.tr _ _ _ q1002 (HeckeWeil.Money.NormLemma.ticomm q52 q18)
                              have q1004 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q1003
                              have q1005 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast k)) q1004
                              have q1008 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q6 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _)) (HeckeWeil.Money.NormLemma.qp_nat 1)
                              have q1009 := HeckeWeil.Money.NormLemma.tr _ _ _ q1008 (HeckeWeil.Money.NormLemma.rpnat q6 1)
                              have q1010 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.L u) 2) q1009
                              have q1011 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q1010
                              have q1012 := HeckeWeil.Money.NormLemma.tr _ _ _ q1011 (HeckeWeil.Money.NormLemma.ticomm s q25)
                              have q1013 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast qi1)) q1012
                              have q1014 := HeckeWeil.Money.NormLemma.tr _ _ _ q1013 (@HeckeWeil.Money.NormLemma.tr _ _ q33 (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass q25 s _))
                              have q1015 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q1014
                              have q1016 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast k)) q1015
                              have q1022 := HeckeWeil.Money.Translate.rdiv (s * ParamV.P u ^ Param.C) (q2 ^ 2)
                              have q1023 := HeckeWeil.Money.NormLemma.tr _ _ _ q1022 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q29 (@HeckeWeil.Money.NormLemma.co₂ _ s s _ q17
                                (HeckeWeil.Money.NormLemma.rr s) q1001) (@HeckeWeil.Money.NormLemma.co _ _ q28 q989)) (@HeckeWeil.Money.NormLemma.ticomm _ q29))
                              have q1024 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast qi1)) q1023
                              have q1025 := HeckeWeil.Money.NormLemma.tiass q29 (s * q17) (Nat.cast qi1)
                              have q1026 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q29) (@HeckeWeil.Money.NormLemma.tr _ _ q43 (@HeckeWeil.Money.NormLemma.tiass s q17 _)
                                (@HeckeWeil.Money.NormLemma.co₂ _ s s _ _ (HeckeWeil.Money.NormLemma.rr s) (@HeckeWeil.Money.NormLemma.ticomm q17 _)))
                              have q1027 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (HeckeWeil.Money.NormLemma.tr _ _ _ q1025 q1026)
                              have q1028 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q1024 q1027) (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
                              let q1035 := HeckeWeil.Money.scale 1 q34
                              have q1036 := HeckeWeil.Money.payLeft _ _ _ q1035 _ (HeckeWeil.Money.payLeaf 0 1 q53)
                              have q1037 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast k)) _ q1036
                              have q1038 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q53 + q1035) _ (HeckeWeil.Money.payLeaf 1 1 (Nat.cast k))
                              have q1044 := fun (q1032 : q53 < Nat.cast k) (q1033 : Nat.cast k ≤ q34) => have q1039 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1037 q1038 q1032 :); have q1040 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1038
                                (@HeckeWeil.Money.payRight 1 _ _ _ q34 (@HeckeWeil.Money.payRight 1 q1035 _ _ q34 (@HeckeWeil.Money.payLeaf 1 1 q34))) q1033 :); have q1043 := (fun (q1034 : q34 < q53) =>
                                have q1041 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q34 (@HeckeWeil.Money.payRight 1 q1035 _ _ q34 (@HeckeWeil.Money.payLeaf 1 1 q34))) q1037 q1034 :);
                                have q1042 := (HeckeWeil.Money.stepTT _ _ _ q1039 (HeckeWeil.Money.stepLT _ _ _ q1040 q1041) :); (HeckeWeil.Money.crash _ q1042 :) :); (HeckeWeil.Money.refuteLt _ _ q1043 :)
                              have q1050 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q906) q909
                              have q1051 := HeckeWeil.Money.DB.logPosLe _ _ q906 (HeckeWeil.Money.weakenEq _ _ q905)
                              have q1052 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                              have q1053 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) (10 ^ 6)
                              have q1054 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
                              have q1055 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
                              have q1056 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
                              have q1057 := HeckeWeil.Money.NormLemma.tr _ _ _ q1054 (HeckeWeil.Money.NormLemma.tr _ _ _ q1055 q1056)
                              have q1058 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q1057
                              have q1059 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1058) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
                              have q1060 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q1059
                              have q1061 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
                              have q1062 := HeckeWeil.Money.NormLemma.tr _ _ _ q1053 (HeckeWeil.Money.NormLemma.tr _ _ _ q1060 q1061)
                              have q1063 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q1062
                              have q1064 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q6 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _)) q1063
                              have q1065 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) (OfScientific.ofScientific 1000001 true 6)) _ _ (HeckeWeil.Money.NormLemma.rr q14) q1064
                              have q1066 := HeckeWeil.Money.Translate.yes _ _ q1065 (@And.right _ _ (@ParamV.P_bounds u))
                              have q1067 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                              have q1069 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q921 q956)
                              have q1070 := fun (q1 : ¬Nat.cast k ≤ Nat.cast j * q2 ^ 2 * ParamV.L u ^ 3000 / ParamV.P u ^ Param.C) => have q1006 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1005 q1) :);
                                have q1007 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.mulNN _ _ q983 q986) q1006 :); have q1017 := (HeckeWeil.Money.stepTL _ _ _ q1007 (HeckeWeil.Money.Translate.yes _ _ q1016 ht) :);
                                have q1018 := (HeckeWeil.Money.protectCut _ q977 (HeckeWeil.Money.protectCut _ q982 q1017) (HeckeWeil.Money.DB.evenNN q6 1) :); have q1019 := (HeckeWeil.Money.protectCut _ q971 q1018
                                (HeckeWeil.Money.relax _ _ hs) :); have q1020 := (HeckeWeil.Money.DB.mulPP _ _ q1019 (HeckeWeil.Money.DB.evenPos _ 20000000 q910) :); have q1021 := (HeckeWeil.Money.DB.mulPP _ _ q965
                                (HeckeWeil.Money.DB.mulPP _ _ hs q1020) :); have q1029 := (HeckeWeil.Money.stepTL _ _ _ q1021 (HeckeWeil.Money.Translate.yes _ _ q1028 hl) :); have q1030 := (HeckeWeil.Money.DB.mulPP _ _
                                (HeckeWeil.Money.DB.evenPos _ 2 q964) q1029 :); have q1031 := (HeckeWeil.Money.DB.mulPP _ _ q911 (HeckeWeil.Money.DB.mulPP _ _ q957 q1030) :); have q1045 := (HeckeWeil.Money.protectCut _ q1044 q1006
                                (HeckeWeil.Money.Translate.yes _ _ q1016 ht) :); have q1046 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q53) _ _ _ (HeckeWeil.Money.Bridge.right q34) q1031 q1045 :);
                                have q1047 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q957 q1030) :); have q1048 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ hs q1020) :);
                                have q1049 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q982 q1017) :); have q1068 := (HeckeWeil.Money.protectCut _ q502 (HeckeWeil.Money.protectCut _ q527)
                                (HeckeWeil.Money.protectCut _ q559) (HeckeWeil.Money.protectCut _ q582) (HeckeWeil.Money.protectCut _ q901) q1046 q955 q1047 q957 (HeckeWeil.Money.DB.mulLogP _ _ q1031) (HeckeWeil.Money.DB.mulLogP _ _ q1030)
                                (@HeckeWeil.Money.DB.logPosLe _ _ q1021 (HeckeWeil.Money.Translate.yes _ _ q1028 hl)) (HeckeWeil.Money.DB.mulLogP _ _ q1021) q1048 (HeckeWeil.Money.DB.mulLogP _ _ q1020)
                                (HeckeWeil.Money.DB.mulLogP _ _ q1018) q1049 (HeckeWeil.Money.DB.mulLogP _ _ q1017) q1050 q1051 (HeckeWeil.Money.DB.rpLog _ _ _ q952 q953) (@HeckeWeil.Money.DB.logPosLe _ q9 (@Real.exp_pos _) q938) q1052
                                (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q1066 (@Real.log_exp _) q1067
                                (HeckeWeil.Money.DB.powLog q4 100) (Real.log_inv q28) (HeckeWeil.Money.DB.powLog q6 2) (HeckeWeil.Money.DB.powLog q6 3000) (HeckeWeil.Money.DB.mulScale 99 0 q5)
                                (Real.log_inv q17) HeckeWeil.Money.DB.onePos :); (HeckeWeil.Money.badPair _ _ q1068 q1069 :)
                              exact Classical.byContradiction q1070)
                           | (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                              let q3 : ℝ := Nat.cast (ParamV.D u)
                              let q4 := Real.log (Nat.cast (Param.r u.base))
                              have q5 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                              have q15 := fun (q6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q7 : HeckeWeil.Money.scale 10000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q6 :);
                                have q10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _)))
                                (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q7 :); have q14 := (fun (q8 : HeckeWeil.Money.scale 4 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q11 q8 :); have q13 := (HeckeWeil.Money.stepTT _ _ _ q9 (HeckeWeil.Money.stepTT _ _ _ q10 q12) :); (HeckeWeil.Money.crash _ q13 :) :);
                                (HeckeWeil.Money.refuteLt _ _ q14 :)
                              have q16 := HeckeWeil.Money.protectCut _ q15 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                              have q17 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                (HeckeWeil.Money.Bridge.dyadic _ _ _ q5 2) HeckeWeil.Money.DB.onePos q16
                              have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                              have q19 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q18
                              have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ q19 (@HeckeWeil.Money.NormLemma.ti1' _)
                              have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q20
                              let q22 : ℝ := Nat.cast u.base.t
                              have q23 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q21) (HeckeWeil.Money.NormLemma.rr q22)
                              have q24 := HeckeWeil.Money.Translate.yes _ _ q23 (Param.t_big u.base)
                              have q25 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q24
                              let q27 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q22)
                              let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q22
                              have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q27) _ (HeckeWeil.Money.payLeaf 0 1 q28)
                              have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q31
                              have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q28) _ (HeckeWeil.Money.payLeaf 1 1 q27)
                              have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q33
                              have q39 := fun (q26 : q27 = q28) (q29 : q27 ≤ q4) => have q35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q34 (HeckeWeil.Money.flipEq _ _ q26) :); have q38 := (fun (q30 : q4 < q28) =>
                                have q36 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q27 q4 q34 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q29) (@HeckeWeil.Money.payLt 0 _ _ _ q4 q28
                                (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q32 q30) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q35 q36) :) :); (HeckeWeil.Money.refuteLt _ _ q38 :)
                              have q40 := HeckeWeil.Money.NormLemma.ticomm q22 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q42 := HeckeWeil.Money.DB.rpPos _ q22 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q43 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                              have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q22 q22 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q22)))
                              have q45 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q43 q44) (Param.r_eq u.base)
                              have q46 := HeckeWeil.Money.DB.logPosLe _ _ q42 (HeckeWeil.Money.flipEq _ _ q45)
                              have q47 := HeckeWeil.Money.protectCut _ q39 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) q46
                              have q48 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q4) (HeckeWeil.Money.DB.mulPP _ _ q17 q25) q47
                              let q50 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
                              have q54 := fun (q49 : q50 ≤ 0) => have q53 := (fun (q51 : 0 < q4) => have q52 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q4) q51 :); (HeckeWeil.Money.absurdLt _ _ q52 q49 :) :);
                                (HeckeWeil.Money.refuteLt _ _ q53 :)
                              let q56 := HeckeWeil.Money.scale 1 q50
                              let q57 := HeckeWeil.Money.scale 100 q4
                              let q61 := q3 ^ 2
                              let q62 := q61 * Nat.cast j
                              let q63 := Real.log q62
                              let q64 := Real.log q61
                              let q65 := Real.log (Nat.cast j)
                              let q68 := q61⁻¹
                              let q69 := ParamV.P u ^ 20000000
                              let q70 := s * Nat.cast qi1
                              let q71 := q69 * q70
                              let q72 := Real.log (q68 * q71)
                              let q74 := Real.log q68
                              let q75 := Real.log q71
                              let q77 := Real.log q69
                              let q78 := Real.log q70
                              let q80 := q69⁻¹
                              let q82 := q50 ^ 2000
                              let q83 := q82 * q70
                              let q84 := Real.log q83
                              let q85 := Real.log q82
                              let q87 := HeckeWeil.Money.NormLemma.qp 9 0 * q83
                              let q88 := Real.log q87
                              let q92 := Real.log q22
                              let q101 := q50 ^ 3000
                              let q102 := q101 * q62
                              let q103 := q80 * q102
                              let q108 := Real.log q50
                              let q110 := Real.log q101
                              let q113 := Real.log q80
                              have q115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q77)
                              let q116 := HeckeWeil.Money.scale 20480000 q113
                              let q117 := Real.log q4
                              let q118 := HeckeWeil.Money.scale 20480000000 q117
                              let q119 := q116 + q118
                              have q120 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q119 _ q115)
                              let q121 := HeckeWeil.Money.scale 61440000000 q108
                              let q122 := HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 20480000 q110
                              let q123 := q121 + q122
                              let q124 := HeckeWeil.Money.scale 20480000 q63
                              let q125 := HeckeWeil.Money.scale 20480000 q64 + q124
                              let q126 := HeckeWeil.Money.scale 20480000 (Real.log q102)
                              let q127 := HeckeWeil.Money.scale 20480000 q65 + q126
                              let q128 := q125 + q127
                              let q129 := q123 + q128
                              let q130 := Real.log q103
                              let q131 := HeckeWeil.Money.scale 20480000 q130
                              let q132 := HeckeWeil.Money.scale 20480000 q85 + HeckeWeil.Money.scale 20480000 q78
                              let q133 := q131 + q132
                              let q134 := HeckeWeil.Money.scale 20480000 q84
                              let q135 := q134 + HeckeWeil.Money.scale 20480000 q88
                              let q136 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 q74
                              let q137 := q135 + q136
                              let q138 := q133 + q137
                              let q139 := HeckeWeil.Money.scale 20480000 q75
                              let q140 := q139 + HeckeWeil.Money.scale 20480000 q72
                              let q141 := Real.log q28
                              let q142 := HeckeWeil.Money.scale 20480000000 q141
                              let q143 := HeckeWeil.Money.scale 20480000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q142
                              let q144 := q140 + q143
                              let q145 := HeckeWeil.Money.scale 20480000000 q92
                              let q146 := q145 + HeckeWeil.Money.scale 20480000000 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                              let q147 := q144 + q146
                              let q148 := q138 + q147
                              have q149 := HeckeWeil.Money.payLeft _ _ _ q148 _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q120)
                              let q150 := HeckeWeil.Money.scale 40960000 q77
                              let q151 := HeckeWeil.Money.scale 40960000000 (Real.log 1) + q150
                              have q152 := HeckeWeil.Money.payRight _ _ _ q151 _ (@HeckeWeil.Money.payLeft 20480000 q116 _ q118 q113 (@HeckeWeil.Money.payLeaf 20480000 20480000 q113))
                              have q153 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q152
                              have q154 := HeckeWeil.Money.payLeft _ _ _ q148 _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q153)
                              let q156 := HeckeWeil.Money.scale 40960000 q113 + q118
                              let q157 := q151 + q156
                              let q158 := HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q157
                              have q159 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payLeft 61440000000 _ q123 q128 q108 (@HeckeWeil.Money.payLeft 61440000000 _ q121 q122 q108 (@HeckeWeil.Money.payLeaf 0 61440000000 q108)))
                              let q160 := HeckeWeil.Money.scale 0 q108
                              have q161 := HeckeWeil.Money.payScale 20480000 3000 (q158 + (q160 + q122 + q128) + q148) (q158 + q129 + q148) q108 (HeckeWeil.Money.payLeft _ _ _ q148 _ q159)
                              have q162 := HeckeWeil.Money.payLeft _ _ _ q128 _ (@HeckeWeil.Money.payRight 20480000 q122 _ q160 q110 (@HeckeWeil.Money.payRight 20480000 _ _ _ q110 (@HeckeWeil.Money.payLeaf 20480000 20480000 q110)))
                              have q163 := HeckeWeil.Money.payLeft _ _ _ q148 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q162)
                              have q165 := HeckeWeil.Money.payLeft _ _ _ q137 _ (@HeckeWeil.Money.payRight 20480000 _ q132 q131 q85 (@HeckeWeil.Money.payLeft 20480000 _ _ _ q85 (@HeckeWeil.Money.payLeaf 0 20480000 q85)))
                              let q166 := HeckeWeil.Money.scale 40960000 q110
                              let q167 := HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q166
                              let q168 := q158 + (q160 + q167 + q128)
                              have q169 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q165)
                              have q170 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payLeft 40960000000 _ _ q128 q108 (@HeckeWeil.Money.payLeft 40960000000 q160 _ q167 q108 (@HeckeWeil.Money.payLeaf 0 40960000000 q108)))
                              let q171 := q131 + (HeckeWeil.Money.scale 0 q85 + HeckeWeil.Money.scale 20480000 q78)
                              let q172 := q171 + q137 + q147
                              let q173 := HeckeWeil.Money.scale 40960000000 q108
                              let q174 := q173 + q167
                              have q175 := HeckeWeil.Money.payScale 20480000 2000 (q168 + q172) (q158 + (q174 + q128) + q172) q108 (HeckeWeil.Money.payLeft _ _ _ q172 _ q170)
                              have q178 := HeckeWeil.Money.payRight _ _ _ q174 _ (@HeckeWeil.Money.payLeft 20480000 q125 _ q127 q64 (@HeckeWeil.Money.payLeft 20480000 _ _ q124 q64 (@HeckeWeil.Money.payLeaf 20480000 20480000 q64)))
                              have q179 := HeckeWeil.Money.payLeft _ _ _ q172 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q178)
                              have q180 := HeckeWeil.Money.payRight _ _ _ q171 _ (@HeckeWeil.Money.payRight 20480000 q136 _ q135 q74 (@HeckeWeil.Money.payRight 20480000 _ _ _ q74 (@HeckeWeil.Money.payLeaf 20480000 20480000 q74)))
                              let q181 := HeckeWeil.Money.scale 40960000 q64 + q124
                              let q182 := q181 + q127
                              let q183 := q174 + q182
                              let q184 := q158 + q183
                              have q185 := HeckeWeil.Money.payRight _ _ _ q184 _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q180)
                              have q187 := HeckeWeil.Money.payLeaf 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                              have q188 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q187
                              have q189 := HeckeWeil.Money.payLeft _ _ _ q183 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q188)
                              let q190 := HeckeWeil.Money.scale 40960000 q74
                              let q191 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + q190
                              let q192 := q171 + (q135 + q191)
                              let q193 := q192 + q147
                              let q194 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q157 + q183
                              let q195 := q194 + q193
                              have q196 := HeckeWeil.Money.payScale 20480000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q195 (q184 + q193) 1
                                (HeckeWeil.Money.payLeft _ _ _ q193 _ q189)
                              have q197 := HeckeWeil.Money.payLeaf 20480000000 20480000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                              have q198 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0))) _ q197
                              have q199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1) _ q198
                              have q200 := HeckeWeil.Money.payLeft _ _ _ q183 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q199)
                              have q201 := HeckeWeil.Money.payScale 20480000000 1 q195
                                (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 40960000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q157 + q183 + q193) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                (HeckeWeil.Money.payLeft _ _ _ q193 _ q200)
                              have q203 := HeckeWeil.Money.payLeaf 20480000000 20480000000 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                              have q204 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
                                (HeckeWeil.Money.payRight _ _ _ q145 _ q203)
                              have q205 := HeckeWeil.Money.payRight _ _ _ q192 _ (HeckeWeil.Money.payRight _ _ _ q144 _ q204)
                              have q208 := HeckeWeil.Money.payLeaf 40960000000 40960000000 (Real.log 1)
                              have q209 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q208)
                              have q210 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q209
                              let q211 := q145 + HeckeWeil.Money.scale 40960000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                              let q212 := q144 + (q211 + (HeckeWeil.Money.scale 40960000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                              have q213 := HeckeWeil.Money.payLeft _ _ _ (q192 + q212) _ (HeckeWeil.Money.payLeft _ _ _ q183 _ q210)
                              have q215 := HeckeWeil.Money.payRight _ _ _ q171 _ (@HeckeWeil.Money.payRight 20480000 _ q191 q135 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q190 _ (@HeckeWeil.Money.payLeaf 0 20480000 _)))
                              let q216 := HeckeWeil.Money.scale 81920000000 (Real.log 1) + q150 + q156
                              let q217 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q216 + q183
                              have q218 := HeckeWeil.Money.payRight _ _ _ q217 _ (HeckeWeil.Money.payLeft _ _ _ q212 _ q215)
                              have q219 := HeckeWeil.Money.payLeaf 40960000000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                              have q220 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q219
                              have q221 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q211 _ q220)
                              let q222 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + q190
                              let q223 := q171 + (q135 + q222)
                              have q224 := HeckeWeil.Money.payRight _ _ _ q217 _ (HeckeWeil.Money.payRight _ _ _ q223 _ q221)
                              let q225 := q223 + (q144 + (q211 + (HeckeWeil.Money.scale 40980480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                              have q226 := HeckeWeil.Money.payScale 20480000 1 (q217 + (q223 + q212)) (q217 + q225) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q224
                              have q227 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q227
                              have q229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1) _ q228
                              have q230 := HeckeWeil.Money.payLeft _ _ _ q183 _ (HeckeWeil.Money.payLeft _ _ _ q216 _ q229)
                              have q231 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q226 (HeckeWeil.Money.payLeft _ _ _ q225 _ q230)
                              have q233 := HeckeWeil.Money.payLeaf 20480000 40960000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                              have q234 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q233
                              have q235 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q211 _ q234)
                              let q236 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802617000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q216
                              let q237 := q236 + q183
                              have q238 := HeckeWeil.Money.payRight _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q223 _ q235)
                              let q239 := q223 + (q144 + (q211 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                              have q240 := HeckeWeil.Money.payScale 20480000000 2 (q237 + q239) (q237 + (q223 + (q144 + (q211 + (HeckeWeil.Money.scale 40980480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0
                                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q238
                              have q241 := HeckeWeil.Money.payLeaf 0 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                              have q242 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40980480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q241
                              have q243 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q211 _ q242)
                              have q244 := HeckeWeil.Money.payRight _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q223 _ q243)
                              have q245 := HeckeWeil.Money.payLeft _ _ _ q182 _ (@HeckeWeil.Money.payRight 20480000000 q167 _ q173 _ (@HeckeWeil.Money.payLeft 20480000000 _ _ q166 _ (@HeckeWeil.Money.payLeaf 20480000000 20480000000 _)))
                              have q246 := HeckeWeil.Money.payLeft _ _ _ q239 _ (HeckeWeil.Money.payRight _ _ _ q236 _ q245)
                              have q249 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000 40960000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q250 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q249
                              have q251 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1) _ q250
                              let q252 := HeckeWeil.Money.scale 61440000000 (Real.log 1) + q150 + q156
                              let q253 := q173 + (HeckeWeil.Money.scale 40960000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q166)
                              let q254 := q253 + q182
                              have q255 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeft _ _ _ q252 _ q251)
                              let q256 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q252 + q254
                              have q257 := HeckeWeil.Money.payScale 20480000000 2 (q256 + q239)
                                (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802617000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q252 + q254 + q239) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q239 _ q255)
                              have q258 := HeckeWeil.Money.payLeaf 61440000000 20480000000 (Real.log 1)
                              have q259 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q258)
                              have q260 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802617000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q259
                              have q261 := HeckeWeil.Money.payLeft _ _ _ q239 _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q260)
                              have q262 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q241
                              have q263 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q211 _ q262)
                              have q264 := HeckeWeil.Money.payRight _ _ _ q256 _ (HeckeWeil.Money.payRight _ _ _ q223 _ q263)
                              have q266 := HeckeWeil.Money.payLeft _ _ _ q222 _ (@HeckeWeil.Money.payRight 20480000 _ _ q134 q88 (@HeckeWeil.Money.payLeaf 0 20480000 q88))
                              let q267 := q211 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                              let q268 := q144 + q267
                              have q269 := HeckeWeil.Money.payLeft _ _ _ q268 _ (HeckeWeil.Money.payRight _ _ _ q171 _ q266)
                              have q270 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
                              let q271 := q134 + HeckeWeil.Money.scale 0 q88
                              have q272 := HeckeWeil.Money.payRight _ _ _ q271 _ (HeckeWeil.Money.payLeft _ _ _ q190 _ q270)
                              have q273 := HeckeWeil.Money.payLeft _ _ _ q268 _ (HeckeWeil.Money.payRight _ _ _ q171 _ q272)
                              have q274 := HeckeWeil.Money.payRight _ _ _ q171 _ (@HeckeWeil.Money.payLeft 20480000 q271 _ q191 q84 (@HeckeWeil.Money.payLeft 20480000 q134 _ _ q84 (@HeckeWeil.Money.payLeaf 20480000 20480000 q84)))
                              have q275 := HeckeWeil.Money.payRight _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q268 _ q274)
                              have q276 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q256 _ q273) q275
                              let q278 := q271 + q191
                              have q279 := HeckeWeil.Money.payLeft _ _ _ q278 _ (@HeckeWeil.Money.payRight 20480000 _ q132 q131 q85 (@HeckeWeil.Money.payLeft 20480000 _ _ _ q85 (@HeckeWeil.Money.payLeaf 0 20480000 q85)))
                              have q280 := HeckeWeil.Money.payRight _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q268 _ q279)
                              have q281 := HeckeWeil.Money.payLeft _ _ _ q278 _ (@HeckeWeil.Money.payRight 20480000 q132 _ q131 q78 (@HeckeWeil.Money.payRight 20480000 _ _ _ q78 (@HeckeWeil.Money.payLeaf 20480000 20480000 q78)))
                              have q282 := HeckeWeil.Money.payRight _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q268 _ q281)
                              have q284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61440000000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q77)
                              have q285 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q156 _ q284)
                              let q286 := q133 + q278
                              have q287 := HeckeWeil.Money.payLeft _ _ _ (q286 + q268) _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q285)
                              have q288 := HeckeWeil.Money.payLeft _ _ _ q267 _ (@HeckeWeil.Money.payLeft 20480000 q140 _ q143 q75 (@HeckeWeil.Money.payLeft 20480000 q139 _ _ q75 (@HeckeWeil.Money.payLeaf 20480000 20480000 q75)))
                              let q289 := HeckeWeil.Money.scale 20480000 q77
                              let q290 := HeckeWeil.Money.scale 61440000000 (Real.log 1) + q289
                              let q291 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q290 + q156)
                              let q292 := q291 + q254
                              have q293 := HeckeWeil.Money.payRight _ _ _ q292 _ (HeckeWeil.Money.payRight _ _ _ q286 _ q288)
                              have q297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q74)
                              have q298 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payRight _ _ _ q271 _ q297)
                              have q299 := HeckeWeil.Money.payRight _ _ _ q292 _ (HeckeWeil.Money.payLeft _ _ _ q268 _ q298)
                              have q300 := HeckeWeil.Money.payLeft _ _ _ q267 _ (@HeckeWeil.Money.payLeft 20480000 q140 _ q143 q72 (@HeckeWeil.Money.payRight 20480000 _ _ q139 q72 (@HeckeWeil.Money.payLeaf 20480000 20480000 q72)))
                              let q301 := q271 + q136
                              let q302 := q133 + q301
                              have q303 := HeckeWeil.Money.payRight _ _ _ q292 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q300)
                              let q305 := HeckeWeil.Money.scale 0 q65 + q126
                              have q306 := HeckeWeil.Money.payLeft _ _ _ q305 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q124 q64 (@HeckeWeil.Money.payLeaf 20480000 20480000 q64))
                              have q307 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q253 _ q306)
                              let q308 := q139 + HeckeWeil.Money.scale 40960000 q72
                              let q309 := q308 + q143
                              let q310 := q309 + q267
                              let q311 := q302 + q310
                              have q312 := HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payLeaf 0 20480000 q65)
                              have q313 := HeckeWeil.Money.payRight 20480000 (q181 + q305) q182 q253 q65 (HeckeWeil.Money.payRight _ _ _ q181 _ q312)
                              have q314 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payRight _ _ _ q291 _ q313)
                              have q315 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q311 _ q307) q314
                              have q316 := HeckeWeil.Money.payRight _ _ _ q253 _ (@HeckeWeil.Money.payLeft 20480000 q125 _ q305 q63 (@HeckeWeil.Money.payRight 20480000 q124 _ _ q63 (@HeckeWeil.Money.payLeaf 20480000 20480000 q63)))
                              have q317 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payRight _ _ _ q291 _ q316)
                              let q319 := HeckeWeil.Money.scale 20480000 q64 + HeckeWeil.Money.scale 40960000 q63 + q305
                              have q320 := HeckeWeil.Money.payLeft _ _ _ q319 _ (@HeckeWeil.Money.payRight 20480000000 q167 _ q173 _ (@HeckeWeil.Money.payLeft 20480000000 _ _ q166 _ (@HeckeWeil.Money.payLeaf 20480000000 20480000000 _)))
                              let q321 := HeckeWeil.Money.scale 0 q117
                              let q322 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q290 + (HeckeWeil.Money.scale 40960000 q113 + q321))
                              have q323 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payRight _ _ _ q322 _ q320)
                              have q324 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 20480000000 _ q156 q290 q117 (@HeckeWeil.Money.payRight 20480000000 q321 q118 _ q117
                                (@HeckeWeil.Money.payLeaf 0 20480000000 q117)))
                              have q325 := HeckeWeil.Money.payLeft _ _ _ (q253 + q319) _ q324
                              have q326 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q323 (HeckeWeil.Money.payLeft _ _ _ q311 _ q325)
                              have q327 := HeckeWeil.Money.payRight _ _ _ q322 _ (@HeckeWeil.Money.payLeft 20480000000 q174 _ q319 q108 (@HeckeWeil.Money.payLeft 20480000000 q173 q121 q167 q108
                                (@HeckeWeil.Money.payLeaf 40960000000 20480000000 q108)))
                              have q330 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q110)
                              let q331 := q125 + q305
                              have q332 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payRight _ _ _ q121 _ q330)
                              have q333 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payRight _ _ _ q322 _ q332)
                              have q334 := HeckeWeil.Money.payRight _ _ _ (q121 + q167) _ (@HeckeWeil.Money.payLeft 20480000 q125 _ q305 q63 (@HeckeWeil.Money.payRight 20480000 q124 _ _ q63 (@HeckeWeil.Money.payLeaf 20480000 20480000 q63)))
                              have q335 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payRight _ _ _ q322 _ q334)
                              have q336 := HeckeWeil.Money.payRight _ _ _ q123 _ (@HeckeWeil.Money.payRight 20480000 q305 _ q125 _ (@HeckeWeil.Money.payRight 20480000 q126 _ _ _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                              have q337 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payRight _ _ _ q322 _ q336)
                              have q341 := HeckeWeil.Money.payLeft _ _ _ q321 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q113)
                              have q342 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q290 _ q341)
                              let q343 := q123 + q331
                              have q344 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payLeft _ _ _ q343 _ q342)
                              have q345 := HeckeWeil.Money.payLeft _ _ _ q310 _ (@HeckeWeil.Money.payLeft 20480000 q133 _ q301 q130 (@HeckeWeil.Money.payLeft 20480000 q131 _ q132 q130 (@HeckeWeil.Money.payLeaf 20480000 20480000 q130)))
                              let q346 := q290 + (q116 + q321)
                              let q347 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q346 + q343
                              let q349 := HeckeWeil.Money.scale 0 q92 + HeckeWeil.Money.scale 40960000000 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                              let q350 := q349 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                              have q351 := HeckeWeil.Money.payLeft _ _ _ q350 _ (@HeckeWeil.Money.payRight 20480000000 _ q143 q308 _ (@HeckeWeil.Money.payLeft 20480000000 _ _ q142 _ (@HeckeWeil.Money.payLeaf 0 20480000000 _)))
                              let q352 := HeckeWeil.Money.scale 40960000 q130 + q132 + q301
                              have q353 := HeckeWeil.Money.payRight _ _ _ q347 _ (HeckeWeil.Money.payRight _ _ _ q352 _ q351)
                              have q354 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000000 (Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 20480000000 q92)
                              have q355 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q354
                              have q356 := HeckeWeil.Money.payRight _ _ _ q352 _ (HeckeWeil.Money.payRight _ _ _ q309 _ q355)
                              have q357 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q353 (HeckeWeil.Money.payRight _ _ _ q347 _ q356)
                              have q358 := HeckeWeil.Money.payLeaf 20480000000 20480000000 q141
                              have q359 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q358
                              have q360 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q308 _ q359)
                              have q361 := HeckeWeil.Money.payRight _ _ _ q347 _ (HeckeWeil.Money.payRight _ _ _ q352 _ q360)
                              have q364 := HeckeWeil.Money.payLeaf 0 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1
                              have q365 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q364
                              have q366 := HeckeWeil.Money.payLeft _ _ _ q343 _ (HeckeWeil.Money.payLeft _ _ _ q346 _ q365)
                              let q367 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 40960000000 q141
                              let q368 := q308 + q367
                              let q369 := q352 + (q368 + q350)
                              let q370 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q346 + q343 + q369
                              have q371 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065876161604 6931 q370 (q347 + q369) 1
                                (HeckeWeil.Money.payLeft _ _ _ q369 _ q366)
                              have q372 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761657000000 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761616040000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q373 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q372
                              have q374 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q373
                              have q375 := HeckeWeil.Money.payLeft _ _ _ q343 _ (HeckeWeil.Money.payLeft _ _ _ q346 _ q374)
                              let q376 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001317523273040000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q346 + q343 + q369
                              have q377 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065876161604 10000 q370 q376 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q369 _ q375)
                              have q380 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658856688970000 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658666584070000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q380
                              have q382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q381
                              have q383 := HeckeWeil.Money.payLeft _ _ _ q343 _ (HeckeWeil.Money.payLeft _ _ _ q346 _ q382)
                              let q384 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658856688970000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q346 + q343 + q369
                              have q385 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065866658407 10000 q384 q376 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q369 _ q383)
                              have q386 := HeckeWeil.Money.payLeaf 0 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1
                              have q387 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658856688970000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q386
                              have q388 := HeckeWeil.Money.payLeft _ _ _ q343 _ (HeckeWeil.Money.payLeft _ _ _ q346 _ q387)
                              let q389 := HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658856688970000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q346 + q343 + q369
                              have q390 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065866658407 6932 q384 q389 1 (HeckeWeil.Money.payLeft _ _ _ q369 _ q388)
                              have q391 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761636520000 95052450000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q391
                              have q393 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1) _ q392
                              have q394 := HeckeWeil.Money.payLeft _ _ _ q343 _ (HeckeWeil.Money.payLeft _ _ _ q346 _ q393)
                              let q395 := HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761636520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q346
                              let q396 := q395 + q343
                              let q397 := q396 + q369
                              have q398 := HeckeWeil.Money.payScale 9995000 9510 q397 q389 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q369 _ q394)
                              have q399 := HeckeWeil.Money.payLeaf 20480000 40939520000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                              have q400 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q399
                              have q401 := HeckeWeil.Money.payRight _ _ _ q368 _ (HeckeWeil.Money.payRight _ _ _ q349 _ q400)
                              have q402 := HeckeWeil.Money.payRight _ _ _ q396 _ (HeckeWeil.Money.payRight _ _ _ q352 _ q401)
                              have q403 := HeckeWeil.Money.payScale 9995000 4096 q397 (q396 + (q352 + (q368 + (q349 + (HeckeWeil.Money.scale 40960000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q402
                              have q404 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q92) _ q203
                              have q405 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0))) _ q404
                              have q406 := HeckeWeil.Money.payRight _ _ _ q352 _ (HeckeWeil.Money.payRight _ _ _ q368 _ q405)
                              have q407 := HeckeWeil.Money.payRight _ _ _ q352 _ (@HeckeWeil.Money.payRight 20480000000 _ q146 q368 q92 (@HeckeWeil.Money.payLeft 20480000000 _ _ _ q92 (@HeckeWeil.Money.payLeft 20480000000 _ q145 _ q92
                                (HeckeWeil.Money.payLeaf 0 20480000000 q92))))
                              have q411 := HeckeWeil.Money.payLeft _ _ _ q367 _ (@HeckeWeil.Money.payRight 20480000 _ _ q139 q72 (@HeckeWeil.Money.payLeaf 20480000 20480000 q72))
                              have q412 := HeckeWeil.Money.payRight _ _ _ q352 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q411)
                              have q413 := HeckeWeil.Money.payRight _ _ _ q123 _ (HeckeWeil.Money.payRight _ _ _ q125 _ q312)
                              let q414 := q140 + q367 + q146
                              have q415 := HeckeWeil.Money.payLeft _ _ _ (q352 + q414) _ (HeckeWeil.Money.payRight _ _ _ q395 _ q413)
                              have q417 := HeckeWeil.Money.payLeft _ _ _ q414 _ (@HeckeWeil.Money.payLeft 20480000 q133 _ q301 q130 (@HeckeWeil.Money.payLeft 20480000 q131 _ q132 q130 (@HeckeWeil.Money.payLeaf 20480000 20480000 q130)))
                              let q418 := q395 + q129
                              have q419 := HeckeWeil.Money.payLeft _ _ _ q136 _ (@HeckeWeil.Money.payRight 20480000 _ _ q134 q88 (@HeckeWeil.Money.payLeaf 0 20480000 q88))
                              have q420 := HeckeWeil.Money.payLeft _ _ _ q414 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q419)
                              have q423 := HeckeWeil.Money.payRight _ _ _ q418 _ (@HeckeWeil.Money.payRight 20480000000 _ q414 q138 q141 (@HeckeWeil.Money.payLeft 20480000000 _ _ q146 q141
                                (@HeckeWeil.Money.payRight 20480000000 _ q367 q140 q141 q359)))
                              have q424 := HeckeWeil.Money.payRight _ _ _ q116 _ (HeckeWeil.Money.payLeaf 0 20480000000 q117)
                              have q425 := HeckeWeil.Money.payRight 20480000000 (q116 + q321) q119 q290 q117 q424
                              have q426 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761636520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q425
                              let q427 := q138 + (q140 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q142) + q146)
                              have q428 := HeckeWeil.Money.payLeft _ _ _ q427 _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q426)
                              have q430 := HeckeWeil.Money.payLeaf 40960000000 20480000000 (Real.log 1)
                              have q431 := HeckeWeil.Money.payLeft 20480000000 (HeckeWeil.Money.scale 40960000000 (Real.log 1) + q289) q290 q119 (Real.log 1) (HeckeWeil.Money.payLeft _ _ _ q289 _ q430)
                              have q432 := HeckeWeil.Money.payRight _ _ _
                                (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761636520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q431
                              have q433 := HeckeWeil.Money.payLeft _ _ _ q427 _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q432)
                              have q434 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761636520000 40960000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q435 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q434
                              have q436 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1) _ q435
                              let q437 := HeckeWeil.Money.scale 40960000000 (Real.log 1) + q289 + q119
                              have q438 := HeckeWeil.Money.payLeft _ _ _ q129 _ (HeckeWeil.Money.payLeft _ _ _ q437 _ q436)
                              let q439 := HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658802596520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q437 + q129
                              have q440 := HeckeWeil.Money.payScale 20480000000 2
                                (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000456587676077324 1 + (HeckeWeil.Money.scale 20480000000
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658761636520000
                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q437 + q129 + q427) (q439 + q427) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q427 _ q438)
                              have q441 := HeckeWeil.Money.payLeft _ _ _ q146 _ (@HeckeWeil.Money.payRight 20480000000 _ q143 q140 _ (@HeckeWeil.Money.payLeft 20480000000 _ _ q142 _ (@HeckeWeil.Money.payLeaf 0 20480000000 _)))
                              have q442 := HeckeWeil.Money.payRight _ _ _ q439 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q441)
                              have q448 := fun (q55 : q56 = q57 → q27 = q28 → 0 < q50 → q4 ≤ q27 → 0 < q28) (q58 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0))) (q59 : q28 ≤ q4) (q60 : q63 = q64 + q65) (q66 : 0 < q62) (q67 : q72 ≤ q65) (q73 : q72 = q74 + q75) (q76 : q75 = q77 + q78) (q79 : 0 < q80) (q81 : q84 = q85 + q78)
                                (q86 : q88 = Real.log (HeckeWeil.Money.NormLemma.qp 9 0) + q84) (q89 : q4 ≤ q27) (q90 : q27 = q28) (q91 : Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q92) (q93 : HeckeWeil.Money.scale 9510 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q94 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q95 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log
                                (HeckeWeil.Money.NormLemma.qp 3 0)) (q96 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                (q97 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q98 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0))) (q99 : Real.log 1 = 0) (q100 : q103 < q87) (q104 : Real.log (Real.exp
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                (q105 : HeckeWeil.Money.scale 1
                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                (q106 : q74 = -q64) (q107 : q85 = HeckeWeil.Money.scale 2000 q108) (q109 : q110 = HeckeWeil.Money.scale 3000 q108) (q111 : q56 = q57) (q112 : q113 = -q77) => have q155 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (HeckeWeil.Money.payNeg _ _ _ _ q149) q154 (HeckeWeil.Money.flipEq _ _ q112) :); have q164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q161 q163 (@HeckeWeil.Money.flipEq q110 _ q109) :);
                                have q176 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q175 (@HeckeWeil.Money.weakenEq q85 _ q107) :); have q177 := (HeckeWeil.Money.stepLL _ _ _ q155 (HeckeWeil.Money.stepLL _ _ _ q164 q176) :);
                                have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q179) q185 (HeckeWeil.Money.flipEq _ _ q106) :); have q202 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q196 q201
                                (@HeckeWeil.Money.flipEq _ _ q105) :); have q206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q193 _ q200) (HeckeWeil.Money.payRight _ _ _ q194 _ q205)
                                (@HeckeWeil.Money.flipEq _ _ q104) :); have q207 := (HeckeWeil.Money.stepLL _ _ _ q186 (HeckeWeil.Money.stepLL _ _ _ q202 q206) :); have q214 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (@HeckeWeil.Money.payZero 40960000000 _) q213 (HeckeWeil.Money.flipEq _ _ q99) :); have q232 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q218 q231 (@HeckeWeil.Money.weakenEq _ _ q96) :);
                                have q247 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q240 q244) q246 (@HeckeWeil.Money.flipEq _ _ q95) :); have q248 := (HeckeWeil.Money.stepLL _ _ _ q214
                                (HeckeWeil.Money.stepLL _ _ _ q232 q247) :); have q265 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q257 q261) q264 (@HeckeWeil.Money.flipEq _ _ q94) :);
                                have q277 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q256 _ q269) q276 (@HeckeWeil.Money.weakenEq q88 _ q86) :); have q283 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q275
                                (HeckeWeil.Money.payPlus _ _ _ _ _ _ q280 q282) (@HeckeWeil.Money.weakenEq q84 _ q81) :); have q294 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q287 q282) q293
                                (@HeckeWeil.Money.flipEq q75 _ q76) :); have q295 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q265 q277) (HeckeWeil.Money.stepLL _ _ _ q283 q294) :);
                                have q296 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q177 q207) (HeckeWeil.Money.stepLL _ _ _ q248 q295) :); have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (HeckeWeil.Money.payPlus _ _ _ _ _ _ q299 q293) q303 (@HeckeWeil.Money.flipEq q72 _ q73) :); have q318 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q315 q317 (@HeckeWeil.Money.flipEq q63 _ q60) :);
                                have q408 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q396 _ q406) (HeckeWeil.Money.payRight _ _ _ q396 _ q407) q91 :); have q409 := (HeckeWeil.Money.stepLL _ _ _
                                (HeckeWeil.Money.payLe _ _ _ _ _ _ q398 q403 q93) q408 :); have q410 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q385 q390 q97) q409 :); have q416 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (HeckeWeil.Money.payRight _ _ _ q396 _ q412) q415 q67 :); have q443 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q433 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q440 q442) q58 :); have q447 := (fun (q114 : 0 < q50) =>
                                have q328 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q326 (HeckeWeil.Money.payLeft _ _ _ q311 _ q327) (@HeckeWeil.Money.flipEq q108 _ (@HeckeWeil.Money.DB.mulLogP _ q4 q114)) :);
                                have q329 := (HeckeWeil.Money.stepLL _ _ _ q304 (HeckeWeil.Money.stepLL _ _ _ q318 q328) :); have q338 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 3000 q114) q66 :);
                                have q339 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q338) :); have q340 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q333 q335) q337 q339 :);
                                have q348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q344 q337) (HeckeWeil.Money.payRight _ _ _ q347 _ q345) (@HeckeWeil.Money.flipEq q130 _
                                (@HeckeWeil.Money.DB.mulLogP q80 q102 (@HeckeWeil.Money.DB.mulPP q80 q102 q79 q338))) :); have q362 := (HeckeWeil.Money.DB.mulLogP _ _ (q55 q111 q90 q114 q89) :);
                                have q363 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q357 q361 (HeckeWeil.Money.flipEq _ _ q362) :); have q378 := (HeckeWeil.Money.stepLT _ _ _ q363 (HeckeWeil.Money.payLt _ _ _ _ _ _ q371 q377 q98) :);
                                have q379 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q340 q348) q378 :); have q421 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q79 q338) q100 :);
                                have q422 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q418 _ q417) (HeckeWeil.Money.payRight _ _ _ q418 _ q420) q421 :); have q429 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q423 q428
                                (@HeckeWeil.Money.Bridge.cmpLe _ q28 q141 (@HeckeWeil.Money.Bridge.right q28) _ q4 q117 (HeckeWeil.Money.Bridge.right q4) (q55 q111 q90 q114 q89) q59) :); have q444 := (HeckeWeil.Money.stepTL _ _ _
                                (HeckeWeil.Money.stepLT _ _ _ q416 q422) (HeckeWeil.Money.stepLL _ _ _ q429 q443) :); have q445 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q329 q379)
                                (HeckeWeil.Money.stepTT _ _ _ q410 q444) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q296 q445) :) :); (HeckeWeil.Money.refuteLt _ _ q447 :)
                              let q454 := HeckeWeil.Money.scale 0 q50
                              let q455 := HeckeWeil.Money.scale 100 q28
                              let q456 := q455 + HeckeWeil.Money.scale 100 q27
                              let q457 := q57 + q454 + q456
                              have q458 := HeckeWeil.Money.payScale 1 1 q457 (q57 + q56 + q456) q50 (@HeckeWeil.Money.payLeft 1 _ _ _ q50 (@HeckeWeil.Money.payRight 1 _ q56 q57 q50 (@HeckeWeil.Money.payLeaf 0 1 q50)))
                              let q459 := HeckeWeil.Money.scale 200 q4 + q454
                              have q460 := HeckeWeil.Money.payScale 1 100 q457 (q459 + q456) q4 (@HeckeWeil.Money.payLeft 100 _ _ q456 q4 (@HeckeWeil.Money.payLeft 100 q57 _ q454 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
                              have q462 := HeckeWeil.Money.payRight _ _ _ q455 _ (HeckeWeil.Money.payLeaf 0 100 q27)
                              let q463 := HeckeWeil.Money.scale 0 q27
                              have q464 := HeckeWeil.Money.payLeft _ _ _ q463 _ (HeckeWeil.Money.payLeaf 100 100 q28)
                              let q466 := HeckeWeil.Money.scale 200 q28 + q463
                              have q467 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4) _ (HeckeWeil.Money.payLeaf 0 1 q50)
                              have q473 := fun (q449 : q56 = q57) (q450 : q27 = q28) (q451 : 0 < q50) (q452 : q4 ≤ q27) => have q461 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q458 q460 (HeckeWeil.Money.weakenEq _ _ q449) :);
                                have q465 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q459 _ q462) (HeckeWeil.Money.payRight _ _ _ q459 _ q464) (HeckeWeil.Money.weakenEq _ _ q450) :);
                                have q468 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q459 + q466)) (HeckeWeil.Money.payLeft _ _ _ q466 _ q467) q451 :); have q469 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 q57 _ q56 q4 (@HeckeWeil.Money.payLeaf 100 100 q4))) (@HeckeWeil.Money.payRight 100 _ q456 _ q27 q462) q452 :); have q472 := (fun
                                (q453 : q28 ≤ 0) => have q470 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q28 _ (@HeckeWeil.Money.payRight 100 _ q466 _ q28 q464) (@HeckeWeil.Money.payZero 100 _) q453) q469 :);
                                have q471 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q461 q465) (HeckeWeil.Money.stepTL _ _ _ q468 q470) :); (HeckeWeil.Money.crash _ q471 :) :); (HeckeWeil.Money.refuteLe _ _ q472 :)
                              have q474 := HeckeWeil.Money.stepTL _ _ _ q42 (HeckeWeil.Money.flipEq _ _ q45)
                              have q475 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q43 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                              have q476 := HeckeWeil.Money.Translate.r_le _ _ _ _ q475 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                              have q477 := HeckeWeil.Money.Translate.yes _ _ q476 (@And.left _ _ (@ParamV.P_bounds u))
                              have q478 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q474) q477
                              have q479 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
                              have q480 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
                              have q481 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
                              have q482 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q479 (HeckeWeil.Money.NormLemma.tr _ _ _ q480 q481)
                              have q483 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q482
                              have q484 := HeckeWeil.Money.Translate.yes _ _ q483 (ParamV.D_real u)
                              have q485 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 200000000 q478) (HeckeWeil.Money.flipEq _ _ q484)
                              have q486 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q61) (HeckeWeil.Money.DB.evenPos _ 2 q485)
                              have q492 := fun (q487 : 0 < q83) (q488 : 0 ≤ q82) => have q491 := (fun (q489 : q70 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q488 q489) q487 :); (HeckeWeil.Money.refuteLe _ _ q491 :)
                              have q497 := fun (q493 : 0 < q87) => have q496 := (fun (q494 : q83 ≤ 0) => have q495 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 9 0 q83) q494 :); (HeckeWeil.Money.absurdLe _ _ q495 q493 :) :);
                                (HeckeWeil.Money.refuteLe _ _ q496 :)
                              have q498 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q69) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 10000000)
                              have q499 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
                              have q500 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q3 1) q499
                              have q501 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q50 1500) q500
                              have q502 := HeckeWeil.Money.Translate.rpowN (ParamV.L u) 2000
                              have q503 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q50 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                              have q504 := HeckeWeil.Money.NormLemma.tr _ _ _ q503 (HeckeWeil.Money.NormLemma.rpnat q50 1999)
                              have q505 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ q502 q504
                              have q506 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q505
                              have q507 := HeckeWeil.Money.NormLemma.tr _ _ _ q506 (HeckeWeil.Money.NormLemma.ticomm s q82)
                              have q508 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q507
                              have q509 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast qi1)) q508
                              have q510 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tr _ _ q87 (@HeckeWeil.Money.NormLemma.tiass _ _ _)
                                (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q83 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tiass q82 s _)))
                              have q511 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 1)
                              have q512 := HeckeWeil.Money.NormLemma.tr _ _ _ q511 (HeckeWeil.Money.NormLemma.rpnat q3 1)
                              have q513 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q3 2) q512
                              have q514 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j)) q513
                              have q515 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) q61
                              have q516 := HeckeWeil.Money.Translate.rpowN (ParamV.L u) 3000
                              have q517 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q50 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) (HeckeWeil.Money.NormLemma.qp_nat 2999)
                              have q518 := HeckeWeil.Money.NormLemma.tr _ _ _ q517 (HeckeWeil.Money.NormLemma.rpnat q50 2999)
                              have q519 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3000)))) _ q516 q518
                              have q520 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q514 q515) q519
                              have q521 := HeckeWeil.Money.NormLemma.tr _ _ _ q520 (HeckeWeil.Money.NormLemma.ticomm q62 q101)
                              have q522 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.C
                              have q523 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 19999999)
                              have q524 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 19999999
                              have q525 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 20000000)))) _ q522 (HeckeWeil.Money.NormLemma.tr _ _ _ q523 q524)
                              have q526 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q521 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q525)
                              have q527 := HeckeWeil.Money.NormLemma.tr _ _ _ q526 (HeckeWeil.Money.NormLemma.ticomm q102 q80)
                              have q528 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q527
                              have q529 := HeckeWeil.Money.Translate.r_le (Nat.cast qi1 * (10 * widthV u s)) _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q509 q510) q528
                              have q534 := HeckeWeil.Money.Translate.rdiv (s * ParamV.P u ^ Param.C) (q3 ^ 2)
                              have q535 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q525
                              have q536 := HeckeWeil.Money.NormLemma.tr _ _ _ q535 (HeckeWeil.Money.NormLemma.ticomm s q69)
                              have q537 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q536 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q513)
                              have q538 := HeckeWeil.Money.NormLemma.tr _ _ _ q537 (HeckeWeil.Money.NormLemma.ticomm (q69 * s) q68)
                              have q539 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast qi1)) (HeckeWeil.Money.NormLemma.tr _ _ _ q534 q538)
                              have q540 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q68 _ _)
                                (@HeckeWeil.Money.NormLemma.co₂ _ q68 q68 _ q71 (@HeckeWeil.Money.NormLemma.rr q68) (@HeckeWeil.Money.NormLemma.tiass q69 s _)))
                              have q541 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q539 q540) (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
                              have q545 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q69) (HeckeWeil.Money.DB.evenPos _ 20000000 q478)
                              have q547 := HeckeWeil.Money.DB.logPosLe _ _ q474 (HeckeWeil.Money.weakenEq _ _ q45)
                              have q548 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
                              have q549 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                              have q552 := fun (q1 : ¬Nat.cast qi1 * (10 * widthV u s) ≤ Nat.cast j * q3 ^ 2 * ParamV.L u ^ 3000 / ParamV.P u ^ Param.C) => have q530 := (HeckeWeil.Money.refuteLe _ _
                                (HeckeWeil.Money.Translate.no _ _ q529 q1) :); have q531 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.mulNN _ _ q498 q501) q530 :); have q532 := (HeckeWeil.Money.protectCut _ q492
                                (HeckeWeil.Money.protectCut _ q497 q531) (HeckeWeil.Money.DB.evenNN q50 1000) :); have q533 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 20000000 q478) q532 :);
                                have q542 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.mulPP _ _ q486 q533) (HeckeWeil.Money.Translate.yes _ _ q541 hl) :); have q543 := (HeckeWeil.Money.DB.mulPP _ _
                                (HeckeWeil.Money.DB.evenPos _ 2 q485) q542 :); have q544 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q486 q533) :); have q546 := (HeckeWeil.Money.DB.mulLogP _ _
                                (HeckeWeil.Money.protectCut _ q497 q531) :); have q550 := (HeckeWeil.Money.protectCut _ q448 (HeckeWeil.Money.protectCut _ q473) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
                                (HeckeWeil.Money.Bridge.dyadic _ _ _ q5 2) HeckeWeil.Money.DB.onePos q16) q47 (HeckeWeil.Money.DB.mulLogP _ _ q543) q543 (@HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.mulPP _ _ q486 q533)
                                (HeckeWeil.Money.Translate.yes _ _ q541 hl)) q544 (HeckeWeil.Money.DB.mulLogP _ _ q533) q545 q546 (HeckeWeil.Money.DB.mulLogP _ _ q531) q547 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41)
                                (@HeckeWeil.Money.DB.logPosLe _ q22 (@Real.exp_pos _) q24) q548 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl)
                                (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q530 (@Real.log_exp _) q549 (Real.log_inv q61) (HeckeWeil.Money.DB.powLog q50 2000)
                                (HeckeWeil.Money.DB.powLog q50 3000) (HeckeWeil.Money.DB.mulScale 99 0 q4) (Real.log_inv q69) :); (HeckeWeil.Money.badPair _ _ q48 (HeckeWeil.Money.protectCut _ q54 q550) :)
                              exact Classical.byContradiction q552))

end Arch.FrameV
end OAI.NumberTheory.ShaFiniteness
