-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.ResidueLaw
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-- A fixed large alphabet. -/
structure Ticket where
  code : ShelfModel.Alphabet 32

abbrev World := Finset Ticket
abbrev Reader := World → ℝ
abbrev Form := Reader →ₗ[ℝ] ℝ

/-- Probability functional supported on P, all ordinary. -/
structure Supports (σ : Form) (P : World → Prop) : Prop where
  const (x : ℝ) : σ (fun _ => x) = x
  positive (f : Reader) (B : ℝ)
    (hb : ∀ w, |f w| ≤ B)
    (hp : ∀ w, P w → 0 ≤ f w) : 0 ≤ σ f

/-! ### Parameters

Separate constants for
* horizonH: the sparse horizon H. Testable indices are hyperfinite with
  size polynomial in H.
* `width`: ticket budget. Through exp((log H)^(17/16)).
* `precision`: exp(log log H / log log log log H).
* `ceiling`: exp(precision). Large box usable in multiplicative optimization.
-/

def width : ℝˢ := hexp (hexp ((17/16) * hlog (hlog horizonH)))

def precision : ℝˢ :=
  let l := hlog (hlog horizonH)
  max 2 (hexp (l / hlog (hlog l)))

def ceiling : ℝˢ := hexp precision

def Low (G : Scale) := 1 ≺ₐ[G.v] precision
def Thin (x : ℝˢ) := 1 ≺ₐ[x] ceiling

/-! ### Master oracle -/

abbrev Worlds := fixed World
abbrev Read := Worlds ⟶ᵢ ℝˢ
abbrev Menu := IPred Read

/-- Polynomial in the horizon. -/
def Fits {α : Type u} (s : Hy (Finset α)) :=
  ((Transfer.Prog.read ((_ : PUnit.{1}) × Finset α) (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card (delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset α) (fixed (Finset α)) Transfer.Prog.empty s) (fixed ℝ) (by
       (set_option backward.isDefEq.respectTransparency false in
        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Finset α) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed (Finset α)) _ s _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card ρ.2)) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) (Finset α)) q6 :)
        exact Transfer.doneClose _ _ q8))) : ℝˢ) ≼ₐ[horizonH] 1

/-- The evaluations in an optimization problem must be in this interval. -/
def Box (x : ℝˢ) := 1 < precision - x ∧ precision - x < ceiling

/-- `Wins x y`: x is better (= larger), up to tolerance. -/
def Wins (x y : ℝˢ) :=
  precision - x ≤ (1 + 1/precision^2) * (precision - y)

/-- A weak local oracle. -/
structure Observer (full : Prop) where
  eval : Read → ℝˢ
  realize (s : Hy (Finset Reader)) (t : Worlds) (hs : Fits s) (ht : Fits t) :
    ∃ σ : Hy Form,
      (Transfer.Prog.readProp ((_ : PUnit.{1}) × Form) (fun ρ => Supports (delta% ρ.2) fun x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ)) ∧
      (full → (Transfer.Prog.readProp ((_ : (_ : (_ : PUnit.{1}) × Form) × ℝ) × World) (fun ρ => Supports (delta% (delta% (delta% ρ.1).1).2) fun w => Nat.cast (Finset.card w) ≤ (delta% (delta% ρ.1).2) ∧ (delta% ρ.2) ⊆ w) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Form) × ℝ) (fun ρ => World) Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) width) t))) ∧
      ∀ f : Read, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset Reader) × (World → ℝ)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => World → ℝ) Read
        (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) f)) → eval f = 
                                      (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => DFunLike.coe (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Form) (fun ρ =>
                                         World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) f) (fixed ℝ) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                                             (@Transfer.tr_std q1 Type World) :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :);
                                             have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q13 := (fun (q2 : ShelfModel.Sample → Form) (q3 : Rep q1 σ q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Form) (fixed Form) _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (fun (q7 : ShelfModel.Sample → World → ℝ) (q8 : Rep q1 f q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                             World → ℝ) Read _ f _ q7 q9 q8 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ (fixed ℝ) _ q10 (@Transfer.tr_std q1 Type ℝ) :);
                                             (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ Read _ _ q6 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q13 :)
                                           exact Transfer.doneClose _ _ q15)))

variable {α : Type u} {I : Obj}

theorem Supports.mono {σ : Form} {P Q : World → Prop}
    (h : Supports σ P) (h₀ : ∀ w, P w → Q w) : Supports σ Q :=
  ⟨h.1,fun f B hb hp => h.2 f B hb (fun w hw => hp w (h₀ w hw))⟩

/-! ### Fits -/

def rcard (s : Hy (Finset α)) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Finset α) (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card (delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset α) (fixed (Finset α)) Transfer.Prog.empty s)
  (fixed ℝ) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Finset α) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed
                                             (Finset α)) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card ρ.2)) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                             (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) (Finset α)) q6 :)
                                           exact Transfer.doneClose _ _ q8))

theorem Fits.ofBound {s : Hy (Finset α)} {b : ℝˢ} (hb : b ≼ₐ[horizonH] 1)
    (hs : rcard s ≤ b) : Fits s := by
  have h : 0 ≤ rcard s := by (suffices q0 : ∀ {x6 : Finset α}, @LE.le ℝ _ 0 (Nat.cast (Finset.card x6)) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Finset α) (q7 : Rep q5 s q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed (Finset α)) _ s _ q6
                                   (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card ρ.2)) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :);
                                   (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type u) (Finset α)) q10 :)
                                 have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q19 := (fun
                                   (q2 : ShelfModel.Sample → Finset α) (q3 : Rep q1 s q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed (Finset α)) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                   have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rcard s) _ (fun i => Nat.cast (Finset.card
                                   (q2 i))) q4 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => @q0 (q2 q17)) :);
                                   (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) (Finset α)) q19 :)
                                 exact Transfer.doneClose _ _ q21); clear s hs; intro s); exact Nat.cast_nonneg _
  change rcard s ≼ₐ[horizonH] 1
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := rcard s
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => Tropic.Op.sub q5 q2 b) }) 2 b 7 rfl rfl
   have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => Tropic.Op.sub q5 q2 b) }) 3 (Tropic.Op.sub q5 q2 b) 7 rfl rfl
   have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 b)) (Tropic.Op.leSub q5 q2 b) hs
   have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => Tropic.Op.sub q5 q2 b) }) 0 q6 7 rfl rfl
   have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => Tropic.Op.sub q5 q2 b) }) 1 q2 7 rfl rfl
   have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => Tropic.Op.sub q5 q2 b) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q28 := fun (q1 : ¬Grow horizonH q2 1) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 horizonH q2 q6 q1 (Tropic.Step.sign_zero q5 q2 h q15) :); have q19 := (fun (q9 : ¬Tropic.Promo q5 true q2 b) =>
     have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q10 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :);
     have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) b _ (@Tropic.spot_intro q5 _ 2 b 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
     (@Tropic.Op.subRow q5 q2 b))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => Tropic.Op.sub q5 q2 b) }) true q2 true
     (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q19) :); have q21 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q20 (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q22 hb q21
     (Tropic.Mag.rootMark q5 horizonH) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) b _ q10 q20 (Tropic.Step.cmp_z q5 horizonH q2 q6 q1)
     (@Tropic.Mag.twoMark q5 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q25 q1 q8 _ q24 q26 :); (Tropic.Mag.finish _ _ q27 :)
   exact Classical.byContradiction q28)

theorem fits_empty : Fits (std (∅ : Finset α)) := by
  apply Fits.ofBound (b:=0) (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                 have q6 := fun (q1 : ¬Grow horizonH 0 1) => Tropic.Step.cmp_z q3 horizonH (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                 exact Classical.byContradiction q6))
  (suffices q0 : @LE.le ℝ _ (@Nat.cast ℝ _ (@Finset.card α ∅)) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      let q5 : (Hy (Finset α)) := std ∅
      have q10 := fun (q2 : ShelfModel.Stage) => have q8 := (fun (q3 : ShelfModel.Sample → Finset α) (q4 : Rep q2 q5 q3) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed (Finset α)) _ q5 _ q3
        (@Transfer.Prog.models_empty q2) q4 :); have q7 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card ρ.2)) _ (fixed ℝ) _ q6 (@Transfer.tr_std q2 Type ℝ) :); (Transfer.doneBase q2 _ q7 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) (Finset α)) q8 :)
      have q11 := @Transfer.tr_std ShelfModel.Stage.first (Finset α) ∅
      have q12 := Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed (Finset α)) _ q5 _ (fun i => ∅) q1 q11
      have q13 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q10) _ q12
      have q14 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rcard q5) _ (fun (i : ShelfModel.Sample) => Nat.cast (Finset.card.{u} (α := α) ∅)) q1 q13
      have q15 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q14 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
      have q16 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15
      exact Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0))); simp

theorem fits_singleton (x : Hy α) : Fits ((Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => Finset α) (fun ρ => {(delta% ρ.2)}) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed (Finset α)) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Finset α) (fun ρ => {ρ.2}) _ (fixed (Finset α)) _ q4 (@Transfer.tr_std q1 (Type u) (Finset α)) :);
                                                 (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                               exact Transfer.doneClose _ _ q8)))) := by
  apply Fits.ofBound (b:=1) (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 let q4 := Tropic.Step.one q3
                                 let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                 have q7 := fun (q1 : ¬Grow horizonH 1 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1
                                   (Tropic.Step.cmp_z q3 horizonH q4 q4 q1) _ (Tropic.Mag.zero q3 q5 horizonH) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                 exact Classical.byContradiction q7))
  (suffices q0 : ∀ (x3 : α), @LE.le ℝ _ (Nat.cast (Finset.card {x3})) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → α) (q9 : Rep q7 x q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q8 (@Transfer.Prog.models_empty q7) q9 :);
        have q11 := (Transfer.Prog.fits _ (fun ρ => Finset α) (fun ρ => {ρ.2}) _ (fixed (Finset α)) _ q10 (@Transfer.tr_std q7 (Type u) (Finset α)) :); (Transfer.doneBase q7 _ q11 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type u) α) q12 :)
      have q15 := Transfer.doneClose _ _ q14
      let q16 := Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => Finset α) (fun ρ => {ρ.2}) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed (Finset α)) q15
      have q21 := fun (q4 : ShelfModel.Stage) => have q19 := (fun (q5 : ShelfModel.Sample → Finset α) (q6 : Rep q4 q16 q5) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed (Finset α)) _ q16 _ q5
        (@Transfer.Prog.models_empty q4) q6 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card ρ.2)) _ (fixed ℝ) _ q17 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q18 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type u) (Finset α)) q19 :)
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q22 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed (Finset α)) _ q16 _ (fun i => {q2 i}) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q22) :);
        have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rcard q16) _ (fun i => Nat.cast (Finset.card {q2 i}))
        (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q25 (@Transfer.tr_std q1 ℝ 1) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q26 :); have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q30 :)
      exact Transfer.doneClose _ _ q32); clear x; intro x); simp

theorem Fits.union [DecidableEq α] {s t : Hy (Finset α)}
    (hs : Fits s) (ht : Fits t) : Fits ((Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset α) × Finset α) (fun ρ => Finset α) (fun ρ => (delta% (delta% ρ.1).2) ∪ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset α) (fun ρ =>
      Finset α) (fixed (Finset α)) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset α) (fixed (Finset α)) Transfer.Prog.empty s) t) (fixed (Finset α)) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Finset α) (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed
                                               (Finset α)) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → Finset α) (q5 : Rep q1 t q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Finset α) (fixed (Finset α)) _ t _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Finset α) (fun ρ => ρ.1.2 ∪ ρ.2) _ (fixed (Finset α)) _ q7 (@Transfer.tr_std q1 (Type u)
                                               (Finset α)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) (Finset α)) q9 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) (Finset α)) q11 :)
                                             exact Transfer.doneClose _ _ q13)))) := by
  change rcard s ≼ₐ[horizonH] 1 at hs
  change rcard t ≼ₐ[horizonH] 1 at ht
  apply Fits.ofBound (b:=rcard s+rcard t) (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := rcard s + rcard t
                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                               let q6 := Tropic.Step.one q5
                                               have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                               let q10 := Tropic.Step.two q5
                                               have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => rcard t) fun h => rcard s) }) 3
                                                 (rcard s) 7 rfl rfl
                                               have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => rcard t) fun h => rcard s) }) 2
                                                 (rcard t) 7 rfl rfl
                                               have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => rcard t) fun h => rcard s) }) 1 q2 7 rfl rfl
                                               have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Obj.El (fixed ℝ)) q2)
                                               have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                               have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => rcard t) fun h => rcard s) }) 0 q6 7 rfl rfl
                                               have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => rcard t) fun h => rcard s) }) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                               have q29 := fun (q1 : ¬Grow horizonH q2 1) => have q19 := (fun (q16 : Tropic.Cmp q5 q10 q2 (rcard s)) => have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q11 q6 _
                                                 (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) hs (@Tropic.Step.cmp_link q5 q10 q2 _ q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)) (@Tropic.Mag.rootMark q5 _)) _
                                                 (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _ q13 q1 q8 _ q17 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :); have q22 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2
                                                 (rcard t)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q19) (Tropic.Pack.spot (Nat.pow 7 2))
                                                 (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0
                                                 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22)
                                                 (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q24 ht q23 (Tropic.Mag.rootMark q5 horizonH) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _
                                                 (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q12 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                                 have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q13 q1 q8 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                               exact Classical.byContradiction q29))
  (suffices q0 : ∀ {s t : Finset α}, Nat.cast (Finset.card (s ∪ t)) ≤ HAdd.hAdd (α := ℝ) (Nat.cast (Finset.card s)) (Nat.cast (Finset.card t)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed (Finset α)
      let q10 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset α) (fun ρ => Finset α) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset α) q4 Transfer.Prog.empty s) t
      have q23 := fun (q11 : ShelfModel.Stage) => have q21 := (fun (q12 : ShelfModel.Sample → Finset α) (q13 : Rep q11 s q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset α) q4 _ s _ q12
        (@Transfer.Prog.models_empty q11) q13 :); have q19 := (fun (q14 : ShelfModel.Sample → Finset α) (q15 : Rep q11 t q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset α) q4 _ t _ q14 q16 q15 :);
        have q18 := (Transfer.Prog.fits _ (fun ρ => Finset α) (fun ρ => ρ.1.2 ∪ ρ.2) _ q4 _ q17 (@Transfer.tr_std q11 (Type u) (Finset α)) :); (Transfer.doneBase q11 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11
        (Type u) (Finset α)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type u) (Finset α)) q21 :)
      have q24 := Transfer.doneClose _ _ q23
      let q25 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset α) × Finset α) (fun ρ => Finset α) (fun ρ => ρ.1.2 ∪ ρ.2) q10 q4 q24
      have q30 := fun (q7 : ShelfModel.Stage) => have q28 := (fun (q8 : ShelfModel.Sample → Finset α) (q9 : Rep q7 q25 q8) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset α) q4 _ q25 _ q8 (@Transfer.Prog.models_empty q7) q9 :);
        have q27 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card ρ.2)) _ (fixed ℝ) _ q26 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type u) (Finset α)) q28 :)
      have q36 := @instAddHy._proof_1 ℝ Real.instAdd (rcard s) (rcard t)
      have q44 := fun (q37 : ShelfModel.Stage) => have q42 := (fun (q38 : ShelfModel.Sample → Finset α) (q39 : Rep q37 s q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Finset α) q4 _ s _ q38
        (@Transfer.Prog.models_empty q37) q39 :); have q41 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card ρ.2)) _ (fixed ℝ) _ q40 (@Transfer.tr_std q37 Type ℝ) :); (Transfer.doneBase q37 _ q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type u) (Finset α)) q42 :)
      have q54 := fun (q47 : ShelfModel.Stage) => have q52 := (fun (q48 : ShelfModel.Sample → Finset α) (q49 : Rep q47 t q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Finset α) q4 _ t _ q48
        (@Transfer.Prog.models_empty q47) q49 :); have q51 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card ρ.2)) _ (fixed ℝ) _ q50 (@Transfer.tr_std q47 Type ℝ) :); (Transfer.doneBase q47 _ q51 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type u) (Finset α)) q52 :)
      have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Finset α) (q3 : Rep q1 s q2) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset α) q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q31 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rcard s) _ (fun i => Nat.cast (Finset.card (q2 i)))
        (@Transfer.Prog.models_empty q1) q45 :); have q63 := (fun (q5 : ShelfModel.Sample → Finset α) (q6 : Rep q1 t q5) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Finset α) q4 _ t _ q5 q31 q6 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset α) q4 _ q25 _ (fun i => q2 i ∪ q5 i) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q32) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q30) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rcard q25) _ (fun i => Nat.cast (Finset.card (q2 i ∪ q5 i))) (@Transfer.Prog.models_empty q1) q34 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Finset α) q4 _ t _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rcard t) _ (fun i => Nat.cast (Finset.card (q5 i))) q46 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rcard s + rcard t) _ (fun i =>
        Nat.cast (Finset.card (q2 i)) + Nat.cast (Finset.card (q5 i))) q35 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q57) :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q58 :); have q61 := (fun
        (q60 : ShelfModel.Sample) => @q0 (q2 q60) (q5 q60) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q59 q61) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) (Finset α)) q63 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) (Finset α)) q65 :)
      exact Transfer.doneClose _ _ q67); clear s t hs ht; intro s t)
  exact_mod_cast Finset.card_union_le s t

/-- Fit a Testable list. -/
theorem fits_range [Testable I] (f : I ⟶ᵢ fixed α) :
    ∃ s : Hy (Finset α), Fits s ∧ ∀ x : Hy α, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset α) × α) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset α) (fun ρ => α) (fixed α)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Finset α) (fixed (Finset α)) Transfer.Prog.empty s) x)) ↔ ∃ i, f i = x := by
  have fin : HFinite I := Testable.finite
  obtain ⟨s,h,g⟩ : ∃ s : Hy (Finset α), rcard s ≤ ↑(hcard I) ∧
      ∀ x : Hy α, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset α) × α) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset α) (fun ρ => α) (fixed α)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Finset α) (fixed (Finset α)) Transfer.Prog.empty s) x)) ↔ ∃ i, f i = x := by
    (suffices q0 : ∀ {I : Type u_1}, Finite I → ∀ (f : I → α), ∃ (s : Finset α), LE.le (α := ℝ) (Nat.cast (Finset.card s)) (Nat.cast (Nat.card I)) ∧ ∀ (x : α), x ∈ s ↔ ∃ (i : I), f i = x from (by
        set_option backward.isDefEq.respectTransparency false in
        have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q64 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
          (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (fixed α) _
          (fun i => α) q7 (@Transfer.tr_std q5.stage (Type u) α) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q62 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run
          (q10.run i)) → α) (q12 : Rep q10.stage f q11) => have q57 := (fun (q13 : Hy (Finset α)) (q14 : Reidx q10.stage) (q15 : ShelfModel.Sample → Finset α) (q16 : Rep q14.stage q13 q15) => have q24 := (fun (q17 : ShelfModel.Stage) =>
          have q22 := (fun (q18 : ShelfModel.Sample → Finset α) (q19 : Rep q17 q13 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed (Finset α)) _ q13 _ q18 (@Transfer.Prog.models_empty q17) q19 :);
          have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Finset.card ρ.2)) _ (fixed ℝ) _ q20 (@Transfer.tr_std q17 Type ℝ) :); (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17
          (Type u) (Finset α)) q22 :) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed (Finset α)) _ q13 _ q15 (@Transfer.Prog.models_empty q14.stage) q16 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q24) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rcard q13) _ (fun i => Nat.cast (Finset.card (q15 i))) (@Transfer.Prog.models_empty q14.stage) q26 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q10.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q10) q14) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q5.run (q10.run
          (q14.run i))))) (@Transfer.Prog.models_empty q14.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q10.run (q14.run i)))))) q27 q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q55 := (fun (q34 : Hy α)
          (q35 : Reidx q14.stage) (q36 : ShelfModel.Sample → α) (q37 : Rep q35.stage q34 q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Finset α) (fixed (Finset α)) _ q13 _ (fun i => q15 (q35.run i))
          (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q16 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q34 _ q36 q38 q37 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q39 :);
          have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q14) q35 :); have q53 := (fun (q42 : Obj.El I) (q43 : Reidx q35.stage) (q44 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q14.run (q35.run (q43.run i))))))
          (q45 : Rep q43.stage q42 q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q10.run (q14.run (q35.run (q43.run i))))))
          (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ I _ q41 q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (fixed α) _ (fun i => α) q46 (@Transfer.tr_std q43.stage
          (Type u) α) :); have q48 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q11 q12 q14) q35) q43 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed α)) _ f _ (fun i => q11 (q14.run (q35.run
          (q43.run i)))) q47 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q42 _ q44 q49 q45 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed α) f q42) _ q50 :); (Transfer.tr_eq _ _
          (ieval f q42) _ _ _ q51 (Rep.reidx q37 q43) :) :); have q54 := (Transfer.tr_ex _ _ (fun i => ieval f i = q34) (fun i i_1 => q11 (q14.run (q35.run i)) i_1 = q36 i) q41 q53 :); (Transfer.tr_iff _ _ _ _ q40 q54 :) :);
          have q56 := (Transfer.tr_all _ _ (fun x => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset α) × α) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset α) (fun ρ => α) (fixed α)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Finset α) (fixed (Finset α)) Transfer.Prog.empty q13) x) ↔ ∃ i, ieval f i = x) (fun i x => x ∈ q15 i ↔ ∃ i_1, q11 (q14.run i) i_1 = x) (@Transfer.tr_std q14.stage (Type u) α) q55 :);
          (Transfer.tr_and _ _ _ _ q33 q56 :) :); have q58 := (Transfer.tr_ex _ _ (fun s => rcard s ≤ hnatCast (hcard I) ∧ ∀ (x : Hy α), Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset α) × α) (fun ρ => ρ.2 ∈ ρ.1.2)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Finset α) (fun ρ => α) (fixed α) (Transfer.Prog.push PUnit.{1} (fun ρ => Finset α) (fixed (Finset α)) Transfer.Prog.empty s) x) ↔ ∃ i, ieval f i = x) (fun (i : ShelfModel.Sample)
          (s : Finset α) => LE.le (α := ℝ) (Nat.cast (Finset.card s)) (Nat.cast (Nat.card.{u_1} (q2 (q5.run (q10.run i))))) ∧ ∀ (x : α), x ∈ s ↔ ∃ (i_1 : q2 (q5.run (q10.run i))), q11 i i_1 = x) (@Transfer.tr_std q10.stage (Type u)
          (Finset α)) q57 :); have q60 := (fun (q59 : ShelfModel.Sample) => q0 (q6 (q10.run q59)) (q11 q59) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q58 q60) :) :); (Transfer.discharge _ _ (Arr I (fixed α)) _ _ q9 q62 :) :);
          (Transfer.dischargeProof _ _ _ fin _ q4 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q65 :)
        exact Transfer.doneClose _ _ q67); rename_i qc0; clear I fits_range qc0 f fin; intro I fin f)
    classical
    let := Fintype.ofFinite I
    refine ⟨Finset.univ.image f, ?_, by simp⟩
    rw [Nat.cast_le, Nat.card_eq_fintype_card]
    simpa using Finset.card_image_le (f:=f) (s:=Finset.univ)
  exact ⟨s,Fits.ofBound (testable_card _) h,g⟩

/-! ### Neighborhoods

Anchoring by agreement on any small family of readings.
-/

open Filter

variable {full : Prop} {ω : Observer full}

def Observer.around (ω : Observer full) : Filter (Observer full) where
  sets := {p | ∃ s : Hy (Finset Reader), Fits s ∧
    ∀ t : Observer full, (∀ f : Read, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset Reader) × (World → ℝ)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ =>
      World → ℝ) Read (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed (Finset Reader)) Transfer.Prog.empty s) f)) → t.eval f = ω.eval f) → p t}
  univ_sets := ⟨_,fits_empty,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s,hs,h⟩ ss
    exact ⟨s,hs,fun t g => ss (h t g)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨s,hs,h⟩ ⟨s',hs',h'⟩
    refine ⟨_,hs.union hs',fun t g =>
      ⟨h t (fun f hf => g f ?_), h' t (fun f hf => g f ?_)⟩⟩
    · (suffices q0 : ∀ (x18 : Finset Reader), ∀ (x19 : World → ℝ), x19 ∈ x18 → ∀ (s' : Finset Reader), x19 ∈ x18 ∪ s' from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed (Finset Reader)
          have q26 := fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → Finset Reader) (q16 : Rep q14 s q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s _ q15
            (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → Finset Reader) (q18 : Rep q14 s' q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s' _ q17 q19 q18 :);
            have q21 := (Transfer.Prog.fits _ (fun ρ => Finset Reader) (fun ρ => ρ.1.2 ∪ ρ.2) _ q4 _ q20 (@Transfer.tr_std q14 Type (Finset Reader)) :); (Transfer.doneBase q14 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q14 Type (Finset Reader)) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type (Finset Reader)) q24 :)
          let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Finset Reader) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) q4 Transfer.Prog.empty s) s'
          have q31 := Transfer.doneClose _ _ q26
          have q45 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
            have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
            have q43 := (fun (q2 : ShelfModel.Sample → Finset Reader) (q3 : Rep q1 s q2) => have q42 := (fun (q8 : ShelfModel.Sample → World → ℝ) (q9 : Rep q1 f q8) => have q40 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), q8
            (q10.run i) ∈ q2 (q10.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q38 := (fun
            (q12 : ShelfModel.Sample → Finset Reader) (q13 : Rep q10.stage s' q12) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s' _ q12 q27 q13 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q26) _ q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset Reader) × Finset Reader) (fun ρ => Finset Reader) (fun ρ =>
            ρ.1.2 ∪ ρ.2) q30 q4 q31) _ (fun i => q2 (q10.run i) ∪ q12 i) (@Transfer.Prog.models_empty q10.stage) q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ (fun i => q8 (q10.run i)) q32
            (Rep.reidx q9 q10) :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q33 :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 _ _ (q11 q35) (q12 q35) :); (Transfer.doneBase q10.stage _
            (Transfer.finish _ _ q34 q36) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type (Finset Reader)) q38 :) :); (Transfer.dischargeProof _ _ _ hf _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
            (@Transfer.Prog.models_push q1 _ _ _ _ f _ q8 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3) q9)) q40 :) :); (Transfer.dischargeFixed _ _ Read _ _ q7 q42 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q43 :)
          exact Transfer.doneClose _ _ q45); clear s hs h s' hs' h' g f hf; intro s f hf s'); exact Finset.mem_union_left _ hf
    · (suffices q0 : ∀ (x18 : Finset Reader), ∀ (x19 : World → ℝ), x19 ∈ x18 → ∀ (s : Finset Reader), x19 ∈ s ∪ x18 from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed (Finset Reader)
          have q26 := fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → Finset Reader) (q16 : Rep q14 s q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s _ q15
            (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → Finset Reader) (q18 : Rep q14 s' q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) q4 _ s' _ q17 q19 q18 :);
            have q21 := (Transfer.Prog.fits _ (fun ρ => Finset Reader) (fun ρ => ρ.1.2 ∪ ρ.2) _ q4 _ q20 (@Transfer.tr_std q14 Type (Finset Reader)) :); (Transfer.doneBase q14 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q14 Type (Finset Reader)) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type (Finset Reader)) q24 :)
          let q28 := Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Finset Reader) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) q4 Transfer.Prog.empty s) s'
          have q29 := Transfer.doneClose _ _ q26
          have q43 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
            have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
            have q41 := (fun (q2 : ShelfModel.Sample → Finset Reader) (q3 : Rep q1 s' q2) => have q40 := (fun (q8 : ShelfModel.Sample → World → ℝ) (q9 : Rep q1 f q8) => have q38 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), q8
            (q10.run i) ∈ q2 (q10.run i)) => have q36 := (fun (q12 : ShelfModel.Sample → Finset Reader) (q13 : Rep q10.stage s q12) => have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _
            (@Transfer.Prog.models_push _ _ _ q4 _ s' _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ q12 (@Transfer.Prog.models_empty q10.stage) q13) (@Rep.reidx q1 q4 _ s' q2 q3 q10)) :); have q30 := (Transfer.Prog.models_push _
            (fun ρ => Finset Reader) q4 _ (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Finset Reader) × Finset Reader) (fun ρ => Finset Reader) (fun ρ => ρ.1.2 ∪ ρ.2) q28 q4 q29) _ (fun i => q12 i ∪ q2 (q10.run i))
            (@Transfer.Prog.models_empty q10.stage) q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ (fun i => q8 (q10.run i)) q30 (Rep.reidx q9 q10) :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.2 ∈ ρ.1.2) _ _ q31 :); have q34 := (fun (q33 : ShelfModel.Sample) => q0 _ _ (q11 q33) (q12 q33) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q32 q34) :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q10.stage Type (Finset Reader)) q36 :) :); (Transfer.dischargeProof _ _ _ hf _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ f _ q8 (@Transfer.Prog.models_push q1
            (PUnit.{1}) _ q4 _ s' _ q2 (@Transfer.Prog.models_empty q1) q3) q9)) q38 :) :); (Transfer.dischargeFixed _ _ Read _ _ q7 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q41 :)
          exact Transfer.doneClose _ _ q43); clear s hs h s' hs' h' g f hf; intro s' f hf s); exact Finset.mem_union_right _ hf

theorem Observer.of_around {p : Observer full → Prop} (h : ω.around.Eventually p) :
    p ω :=
  let ⟨_,_,g⟩ := h
  g _ (fun _ _ => rfl)

theorem Observer.agree (ω : Observer full) (f : Read) :
    ∀ᶠ t in ω.around, t.eval f = ω.eval f :=
  ⟨_,fits_singleton ((Transfer.Prog.read ((_ : PUnit.{1}) × (World → ℝ)) (fun ρ => World → ℝ) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => World → ℝ) Read Transfer.Prog.empty f) (fixed Reader) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q10 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                            (@Transfer.tr_std q1 Type World) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2 (@Transfer.tr_std q1 Type ℝ) :);
                            have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q9 := (fun (q5 : ShelfModel.Sample → World → ℝ) (q6 : Rep q1 f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                            World → ℝ) Read _ f _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => World → ℝ) (fun ρ => ρ.2) _ (fixed Reader) _ q7 (@Transfer.tr_std q1 Type Reader) :);
                            (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ Read _ _ q4 q9 :)
                          exact Transfer.doneClose _ _ q10))) : Hy Reader), fun _ g => g f (by (suffices q0 : ∀ (f : World → ℝ), Membership.mem (γ := Finset Reader) {f} f from (by
                                                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                                                   let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => World → ℝ) Read Transfer.Prog.empty f
                                                                                                   have q20 := fun (q11 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _
                                                                                                     (fun i => World) (@Transfer.Prog.models_empty q11) (@Transfer.tr_std q11 Type World) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q12 (@Transfer.tr_std q11 Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _
                                                                                                     (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q19 := (fun (q15 : ShelfModel.Sample → World → ℝ) (q16 : Rep q11 f q15) =>
                                                                                                     have q17 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ q15 (@Transfer.Prog.models_empty q11) q16 :);
                                                                                                     have q18 := (Transfer.Prog.fits _ (fun ρ => World → ℝ) (fun ρ => ρ.2) _ (fixed Reader) _ q17 (@Transfer.tr_std q11 Type Reader) :);
                                                                                                     (Transfer.doneBase q11 _ q18 :) :); (Transfer.dischargeFixed _ _ Read _ _ q14 q19 :)
                                                                                                   have q21 := Transfer.doneClose _ _ q20
                                                                                                   let q22 := Transfer.Prog.read ((_ : PUnit.{1}) × (World → ℝ)) (fun ρ => World → ℝ) (fun ρ => ρ.2) q10 (fixed Reader) q21
                                                                                                   have q27 := fun (q7 : ShelfModel.Stage) => have q25 := (fun (q8 : ShelfModel.Sample → Reader) (q9 : Rep q7 q22 q8) =>
                                                                                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => Reader) (fixed Reader) _ q22 _ q8 (@Transfer.Prog.models_empty q7) q9 :);
                                                                                                     have q24 := (Transfer.Prog.fits _ (fun ρ => Finset Reader) (fun ρ => {ρ.2}) _ (fixed (Finset Reader)) _ q23 (@Transfer.tr_std q7 Type
                                                                                                     (Finset Reader)) :); (Transfer.doneBase q7 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Reader) q25 :)
                                                                                                   let q31 := Transfer.Prog.push PUnit.{1} (fun ρ => Reader) (fixed Reader) Transfer.Prog.empty q22
                                                                                                   have q32 := Transfer.doneClose _ _ q27
                                                                                                   have q39 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _
                                                                                                     (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :); have q3 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                     Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2 (@Transfer.tr_std q1 Type ℝ) :); have q4 := (Transfer.Prog.rep_readType _
                                                                                                     (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q38 := (fun (q5 : ShelfModel.Sample → World → ℝ) (q6 : Rep q1 f q5) =>
                                                                                                     have q28 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                                                                     have q29 := (Transfer.Prog.models_push _ (fun ρ => Reader) (fixed Reader) _ q22 _ (fun i => q5 i) (@Transfer.Prog.models_empty q1)
                                                                                                     (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q28) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q29 :);
                                                                                                     have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Reader)
                                                                                                     (fun ρ => Finset Reader) (fun ρ => {ρ.2}) q31 (fixed (Finset Reader)) q32) _ (fun i => {q5 i}) (@Transfer.Prog.models_empty q1) q30 :);
                                                                                                     have q34 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ q5 q33 q6 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                                     ρ.2 ∈ ρ.1.2) _ _ q34 :); have q37 := (Transfer.finish _ _ q35 (fun (q36 : ShelfModel.Sample) => q0 (q5 q36)) :);
                                                                                                     (Transfer.doneBase q1 _ q37 :) :); (Transfer.dischargeFixed _ _ Read _ _ q4 q38 :)
                                                                                                   exact Transfer.doneClose _ _ q39); clear f g; intro f); simp)⟩

theorem Observer.agreeAll (ω : Observer full) [Testable I] (f : I ⟶ᵢ Read) :
    ∀ᶠ t in ω.around, ∀ i, t.eval (f i) = ω.eval (f i) := by
  obtain ⟨s,hs,h⟩ := fits_range ((Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → World → ℝ)) (fun ρ => (delta% (delta% ρ.1).2) → World → ℝ) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _)
    (fun ρ => (delta% ρ.2) → World → ℝ) (Arr I Read) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) f) (Arr I (fixed Reader)) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q21 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                                        (@Transfer.tr_std q1 Type World) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :);
                                        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q19 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type _) (GermKit.U.standard (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i =>
                                        World → ℝ) q4 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q18 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → World → ℝ)
                                        (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                        (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Reader) _ (fun i => Reader) q13 (@Transfer.tr_std q10.stage Type Reader) :);
                                        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → World → ℝ) (Arr I Read) _ f _ q11 q13 q12 :);
                                        have q17 := (@Transfer.Prog.fits q10.stage ((ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → World → ℝ)) (fun ρ => ρ.1.2 → World → ℝ) (fun ρ => ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ =>
                                        ρ.2 → World → ℝ) (Arr I Read) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) f) (Arr I (fixed Reader)) (fun i => ⟨⟨PUnit.unit, q2
                                        (q10.run i)⟩, q11 i⟩) q16 q15 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (Arr I Read) _ _ q9 q18 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q19 :)
                                      exact Transfer.doneClose _ _ q21))) : I ⟶ᵢ fixed Reader)
  refine ⟨s,hs,fun _ g i => g _ ?_⟩
  (suffices q0 : ∀ (x12 : Finset Reader), ∀ {x13 : Type u_1}, ∀ (x14 : x13 → World → ℝ), (∀ (x : Reader), @Iff (x ∈ x12) (@Exists x13 (fun (x16 : x13) => @Eq Reader (x14 x16) x))) → ∀ (i : x13), x14 i ∈ x12 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := GermKit.U.standard Type
      let q16 := Arr I Read
      let q21 := fixed Reader
      let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → World → ℝ) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) f
      let q30 := Arr I q21
      have q51 := fun (q31 : ShelfModel.Stage) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q31) (@Transfer.tr_std q31 Type World) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q35 (@Transfer.tr_std q31 Type ℝ) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q49 := (fun
        (q32 : ShelfModel.Sample → Type u_1) (q33 : Rep q31 I q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q32 (@Transfer.Prog.models_empty q31) q33 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Read _ (fun i => World → ℝ) q34 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q48 := (fun (q40 : Reidx q31)
        (q41 : (i : ShelfModel.Sample) → q32 (q40.run i) → World → ℝ) (q42 : Rep q40.stage f q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q32 (q40.run i))
        (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q33 q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i => Reader) q43 (@Transfer.tr_std q40.stage Type Reader) :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → World → ℝ) q16 _ f _ q41 q43 q42 :); have q47 := (@Transfer.Prog.fits q40.stage
        ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → World → ℝ)) (fun ρ => ρ.1.2 → World → ℝ) (fun ρ => ρ.2) q29 q30 (fun i => ⟨⟨PUnit.unit, q32 (q40.run i)⟩, q41 i⟩) q46 q45 :); (Transfer.doneBase q40.stage _ q47 :) :);
        (Transfer.discharge _ _ q16 _ _ q39 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type (u_1 + 1)) (Type u_1)) q49 :)
      have q52 := Transfer.doneClose _ _ q51
      let q53 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → World → ℝ)) (fun ρ => ρ.1.2 → World → ℝ) (fun ρ => ρ.2) q29 q30 q52
      have q92 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q8 (@Transfer.tr_std q1 Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q90 := (fun
        (q2 : ShelfModel.Sample → Finset Reader) (q3 : Rep q1 s q2) => have q88 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Read _ (fun i => World → ℝ) q6 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q11 :); have q87 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q4 (q13.run i) → World → ℝ) (q15 : Rep q13.stage f q14) => have q63 := (fun (q17 : Hy Reader) (q18 : Reidx q13.stage)
        (q19 : ShelfModel.Sample → Reader) (q20 : Rep q18.stage q17 q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ (fun i => q2 (q13.run (q18.run i)))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q13) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Reader) q21 _ q17 _ q19 q22 q20 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q23 :); have q61 := (fun (q25 : Obj.El I) (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → q4 (q13.run (q18.run (q26.run i)))) (q28 : Rep q26.stage q25 q27) =>
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ q52 _ (@Transfer.Prog.models_push _ _ _ q16 _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx
        (Rep.reidx q5 q13) q18) q26)) (@Rep.reidx _ q16 _ f _ (@Rep.reidx _ q16 _ f q14 q15 q18) q26)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q13.run (q18.run
        (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q18) q26) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i => Reader) q55
        (@Transfer.tr_std q26.stage Type Reader) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q30 _ q53 _ (fun i => q14 (q18.run (q26.run i))) q56 q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q25 _ q27 q57 q28 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q21 q53 q25) _ q58 :); (Transfer.tr_eq _ _ (ieval q53 q25) _ _ _ q59 (Rep.reidx q20 q26) :) :); have q62 := (Transfer.tr_ex _ _
        (fun i => ieval q53 i = q17) (fun i i_1 => q14 (q18.run i) i_1 = q19 i) (Rep.reidx (Rep.reidx q5 q13) q18) q61 :); (Transfer.tr_iff _ _ _ _ q24 q62 :) :); have q64 := (Transfer.tr_all _ _ (fun x => Transfer.Prog.readProp
        ((_ : (_ : PUnit.{1}) × Finset Reader) × Reader) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset Reader) (fun ρ => Reader) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset Reader) (fixed
        (Finset Reader)) Transfer.Prog.empty s) x) ↔ ∃ i, ieval q53 i = x) (fun i x => x ∈ q2 (q13.run i) ↔ ∃ i_1, q14 i i_1 = x) (@Transfer.tr_std q13.stage Type Reader) q63 :); have q86 := (fun (q65 : Reidx q13.stage)
        (q66 : ∀ (i : ShelfModel.Sample) (x : Reader), x ∈ q2 (q13.run (q65.run i)) ↔ ∃ i_1, q14 (q65.run i) i_1 = x) => have q84 := (fun (q67 : Reidx q65.stage) (q68 : (i : ShelfModel.Sample) → q4 (q13.run (q65.run (q67.run i))))
        (q69 : Rep q67.stage i q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Finset Reader) (fixed (Finset Reader)) _ s _ (fun i => q2 (q13.run (q65.run (q67.run i)))) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q13) q65) q67) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q13.run (q65.run (q67.run i)))) (@Transfer.Prog.models_empty q67.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q65) q67) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q67.stage) (@Transfer.tr_std q67.stage Type World) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q72 (@Transfer.tr_std q67.stage Type ℝ) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Read _ (fun i => World → ℝ) q71 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ f _ (fun i => q14 (q65.run (q67.run i))) q75
        (@Rep.reidx _ q16 _ f _ (@Rep.reidx _ q16 _ f q14 q15 q65) q67) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q68 q76 q69 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I Read f i) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ (ieval f i) _ (fun i => q14 (q65.run (q67.run i)) (q68 i)) q70 q78 :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q79 :); have q82 := (fun (q81 : ShelfModel.Sample) => q0 _ _ (q66 (q67.run q81)) (q68 q81) :); (Transfer.doneBase q67.stage _ (Transfer.finish _ _ q80 q82) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q5 q13) q65) q84 :) :); (Transfer.dischargeProof _ _ _ h _ q64 q86 :) :); (Transfer.discharge _ _ q16 _ _ q12 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q88 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Finset Reader)) q90 :)
      exact Transfer.doneClose _ _ q92); rename_i qc1 _; clear I agreeAll qc1 f s hs h g i; intro s I f h i)
  exact (h _).mpr ⟨i,rfl⟩

/-- Optimization at a single observer for all menus with _robustly_
bounded values. Robustly here means with some small anchor. -/
structure Spec (ω : Observer full) : Prop where
  opt (s : Hy (Finset (Reader → Prop))) (hs : Fits s)
    (h : ∀ᶠ t in ω.around, ∀ m : Menu, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((World → ℝ) → Prop)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset
                   (Reader → Prop)) (fun ρ => (World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) Transfer.Prog.empty s) m)) →
      (∃ f, f ∈ m) ∧ ∀ f ∈ m, Box (t.eval f)) :
    ∃ p : Menu ⟶ᵢ Read, ∀ m : Menu, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((World → ℝ) → Prop)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset
      (Reader → Prop)) (fun ρ => (World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) Transfer.Prog.empty s) m)) →
      p m ∈ m ∧ ∀ f ∈ m, Wins (ω.eval (p m)) (ω.eval f)

def Ready := ∃ ω : Observer True, Spec ω

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
