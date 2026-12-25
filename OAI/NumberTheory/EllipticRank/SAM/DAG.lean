-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Cast
public import OAI.NumberTheory.EllipticRank.SAM.Decay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Deck
open scoped Clock

theorem mid_self (X : V.Flag) : X.mid X = X := by
  ext1 t
  rw [Flag.mid,Flag.cut_scale (by norm_num)]
  apply le_antisymm
  · rw [Flag.cut_add_le]
    intro a b l
    rcases le_total a b with h|h
    · exact inf_le_right.trans (X.antitone (by linarith only [l,h]))
    · exact inf_le_left.trans (X.antitone (by linarith only [l,h]))
  · simpa using Flag.le_cut_add (X:=X) (Y:=X) (show t / (1/2) ≤ t+t by linarith)

theorem flag_const (F : ℕˢ → V.Flag) (lF : Legal F)
    {a b : ℕˢ} (h : a ≤ b) (m : G.Mod b)
    (st : ∀ i, a ≤ i → i < b → F (i+1) = F i) : F b = F a := by
  ext1 t
  have k (U : V.Sub) : ((F b).cut t ⊓ U).dim = ((F a).cut t ⊓ U).dim := by
    let f (i : ℕˢ) := ((F (a+i)).cut t ⊓ U).dim
    have l : Legal f := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J)
      (legal_auto V J)) (Plot.app (lF J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty a) J) ‹Plot x›)))) (legal_auto t J))) (legal_auto U J))
    have s (i : ℕˢ) (r : i < b-a) : f (i+1) = f i := by
      unfold f
      rw [← add_assoc,st _ (by (suffices q0 : ∀ {x18 : ℕ}, ∀ (x19 : ℕ), @LE.le ℕ _ x18 (@HAdd.hAdd ℕ ℕ ℕ (@instHAdd ℕ Nat.instAddMonoid.toAdd) x18 x19) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q7 := @instAddHy._proof_1 ℕ Nat.instAddMonoid.toAdd a i
                                   have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 i q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q4 q6 q5 :);
                                     have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (a + i) _ (fun i => q2 i + q4 i) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q8) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                     ρ.1.2 ≤ ρ.2) _ _ q9 :); have q12 := (fun (q11 : ShelfModel.Sample) => @q0 (q2 q11) (q4 q11) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q10 q12) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q1 Type ℕ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
                                   exact Transfer.doneClose _ _ q18); clear a h st f l i r; intro a i); omega) (by (suffices q0 : ∀ (x18 : ℕ), ∀ {x19 : ℕ}, ∀ {x20 : ℕ}, (x18 < x19 - x20) → @LT.lt ℕ _ (@HAdd.hAdd ℕ ℕ ℕ (@instHAdd ℕ Nat.instAddMonoid.toAdd) x20 x18) x19 from (by
                                                                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                                                                       have q16 := @instAddHy._proof_1 ℕ Nat.instAddMonoid.toAdd a i
                                                                                                                       have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) =>
                                                                                                                         have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                                         have q27 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 b q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                         ℕ) (fixed ℕ) _ b _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q25 := (fun (q6 : ShelfModel.Sample → ℕ)
                                                                                                                         (q7 : Rep q1 a q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q6 q9 q7 :);
                                                                                                                         have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat b a) _ q10 :);
                                                                                                                         have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (b - a) _ (fun i => q4 i - q6 i) q8 q11 :);
                                                                                                                         have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q24 := (fun (q14 : Reidx q1)
                                                                                                                         (q15 : ∀ (i : ShelfModel.Sample), q2 (q14.run i) < q4 (q14.run i) - q6 (q14.run i)) =>
                                                                                                                         have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q6 (q14.run i))
                                                                                                                         (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q7 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                                                         (fixed ℕ) _ i _ (fun i => q2 (q14.run i)) q17 (Rep.reidx q3 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                                         ℕ) (fixed ℕ) _ (a + i) _ (fun i => q6 (q14.run i) + q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
                                                                                                                         (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q18) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _
                                                                                                                         (fun i => q4 (q14.run i)) q19 (Rep.reidx q5 q14) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                                                         ρ.1.2 < ρ.2) _ _ q20 :); have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 _ (q15 q22)) :);
                                                                                                                         (Transfer.doneBase q14.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ r _ q13 q24 :) :);
                                                                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                                         (@Transfer.tr_std q1 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
                                                                                                                       exact Transfer.doneClose _ _ q31); clear a b h m st f l i r; intro i b a r); omega)]
    have mm : G.Mod (b-a : ℕˢ) := by
      have : b-a ≤ b := by (suffices q0 : ∀ {b a : ℕ}, b - a ≤ b from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 b q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 a q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q4 q6 q5 :);
                                 have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat b a) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (b - a) _ (fun i => q2 i - q4 i)
                                 (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q2 q9 q3 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :);
                                 have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 q12) (q4 q12) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q11 q13) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                               exact Transfer.doneClose _ _ q19); clear a b h m st f l s; intro b a); omega
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hnatCast (b - a)
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := Tropic.Step.one q5
       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
       let q10 := Tropic.Op.sub q5 q2 (hnatCast b)
       let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast b) fun h => q10) }
       have q12 := @hnatCast_le _ _ _ Real.instIsStrictOrderedRing (b - a) b
       have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (hnatCast b)) (Iff.mpr q12 this)
       have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
       have q15 := Tropic.spot_intro q5 q11 2 (hnatCast b) 7 rfl rfl
       have q27 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
       have q29 := fun (q1 : ¬Scale.Mod G q2) => have q21 := (fun (q19 : Tropic.Good q5 true true q2) => have q20 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (b - a)) q19 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q20 :) :);
         have q23 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast b)) => have q16 := (Tropic.Lin.ofSmall q5 q11 true q2 true (hnatCast b) (Tropic.Pack.spot (Nat.pow 7 2)) q15 q9 :); have q17 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q18 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
         (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q17 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot
         (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q18 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q23) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) m q24 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
         have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q15 (Classical.byContradiction q23) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
         have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :)
       exact Classical.byContradiction q29)
    have e := (l.descend mm (fun i r => (s i r).le)).antisymm (l.ascend mm (fun i r => (s i r).ge))
    simpa [f,show a+(b-a)=b by (suffices q0 : ∀ {a b : ℕ}, a ≤ b → a + (b - a) = b from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 b q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q4 q6 q5 :);
                                     have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                     have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _
                                     (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q2
                                     (q9.run i)) q12 (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat b a) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                     (b - a) _ (fun i => q4 (q9.run i) - q2 (q9.run i)) q11 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat a (b - a)) _ q15 :); have q18 := (Transfer.finish _ _
                                     (Transfer.tr_eq _ _ _ _ _ _ q16 (Rep.reidx q5 q9)) (fun (q17 : ShelfModel.Sample) => q0 (q10 q17)) :); (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q19 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                   exact Transfer.doneClose _ _ q24); clear a b h m st f l s mm e; intro a b h); omega] using e
  trans (F b).cut t ⊓ (F a).cut t
  · symm; apply Sub.eq_of_le_of_dim_ge inf_le_left; rw [inf_comm,←k,inf_idem]
  · apply Sub.eq_of_le_of_dim_ge inf_le_right; rw [k,inf_idem]

variable {n : ℕˢ} {I J : NSA.Obj.{0}}

abbrev Op (I J : NSA.Obj.{0}) := I ⟶ᵢ J ⟶ᵢ I

/-- DAG midpoint execution, nodes scheduled by rank with randomness
per rank. No assumptions on rank assignment globally: step applies at each actual
descending gate and fresh slot in range. -/
structure DAG (c : Clock G) (r : I ⟶ᵢ fixed ℕ) (a b : Op I J)
    (X : I → V.Flag) (Y : Deck n J → I → V.Flag) : Prop where
  lic : Legal Y
  within (x i) : (Y x i).Within 0 1
  zero (x i) : r i = 0 → (Y x i).d (X i) ^ 2 ≺ₐ[c.d] 1
  fresh (x t j i) : t < n → r i ≤ t → Y (write x t j) i = Y x i
  step (x t j i) : t < n → r i = t+1 → r (a i j) ≤ t → r (b i j) ≤ t →
    Y (write x t j) i = (Y x (a i j)).mid (Y x (b i j))

def DAG.policy (n : ℕˢ) (r : I ⟶ᵢ fixed ℕ) (a : Op I J) : Policy n I J :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × ((delta% ρ.2) → ℕ)) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ => ℕ → (Fin
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2))
    (fun ρ t x j i => if (delta% (delta% ρ.1).2) i = t + 1 then (delta% ρ.2) i j else i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × ((delta% ρ.2) → ℕ)) (fun ρ =>
    (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Op I J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => (delta% ρ.2) → ℕ) (Arr I (fixed ℕ)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty n) J) I) r) a) (Policy n I J) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q5 (@Transfer.tr_std q1 Type ℕ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q48 := (fun (q8 : Reidx q1)
         (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℕ) (q10 : Rep q8.stage r q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
         have q46 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q8.stage J q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q11 (@Transfer.Prog.models_empty q8.stage) q12 :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q8.run i)) q14 (Rep.reidx q3 q8) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
         have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr J I) _ (fun i => q11 i → q2 (q8.run i)) q13 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q45 := (fun
         (q19 : Reidx q8.stage) (q20 : (i : ShelfModel.Sample) → q2 (q8.run (q19.run i)) → q11 (q19.run i) → q2 (q8.run (q19.run i))) (q21 : Rep q19.stage a q20) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _
         (fun i => ℕ) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage Type ℕ) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q11 (q19.run i)) (@Transfer.Prog.models_empty q19.stage)
         (Rep.reidx q12 q19) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I I) _ (fun i => q2 (q8.run (q19.run i)) → q2 (q8.run (q19.run i))) q35 (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q8) q19)) (Rep.reidx (Rep.reidx q3 q8) q19))) :);
         have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q43 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q19.stage n q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q22
         (@Transfer.Prog.models_empty q19.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q11 (q19.run i)) q24 (Rep.reidx q12 q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ I _ (fun i => q2 (q8.run (q19.run i))) q25 (Rep.reidx (Rep.reidx q3 q8) q19) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ r _ (fun i => q9 (q19.run i)) q26 (Rep.reidx q10 q19) :);
         have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → ρ.1.2) (Op I J) _ a _ q20 q27 q21 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ (HFin n) _ (fun i => Fin (q22 i)) (@Transfer.Prog.models_empty q19.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q11 (q19.run i)) q31 (Rep.reidx q12 q19) :);
         have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Deck n J) _ (fun i => Fin (q22 i) → q11 (q19.run i))
         (@Transfer.Prog.models_empty q19.stage) q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr J (Arr I I)) _ (fun i => q11 (q19.run i) → q2 (q8.run (q19.run i)) → q2 (q8.run (q19.run i))) q34 q37 :);
         have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr (Deck n J) (Arr J (Arr I I))) _ (fun i => (Fin (q22 i) → q11 (q19.run i)) → q11
         (q19.run i) → q2 (q8.run (q19.run i)) → q2 (q8.run (q19.run i))) q29 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q42 := (@Transfer.Prog.fits q19.stage
         ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (ρ.2 → ℕ)) × (ρ.1.2 → ρ.1.1.2 → ρ.1.2)) (fun ρ => ℕ → (Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) → ρ.1.1.1.2 → ρ.1.1.2 → ρ.1.1.2) (fun ρ t x j i =>
         if ρ.1.2 i = t + 1 then ρ.2 i j else i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (ρ.2 → ℕ)) (fun ρ => ρ.1.2 → ρ.1.1.2 → ρ.1.2) (Op I J) (Transfer.Prog.push
         ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) I) r) a) (Policy n I J) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q22 i⟩, q11 (q19.run i)⟩, q2 (q8.run (q19.run i))⟩, q9 (q19.run i)⟩, q20 i⟩) q28 q41 :);
         (Transfer.doneBase q19.stage _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℕ) q43 :) :); (Transfer.discharge _ _ (Op I J) _ _ q18 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q8.stage (Type 1) Type) q46 :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q7 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
       exact Transfer.doneClose _ _ q52))

set_option maxHeartbeats 4000000 in
theorem DAG.run (c : Clock G) [c.Fast] [Nonempty J] (w : (n : ℝˢ) ≼ c.t)
    (r : I ⟶ᵢ fixed ℕ) (a b : Op I J) (X : I → V.Flag)
    (lX : Legal X) (bX : ∀ i, (X i).Within 0 1) (vol : V.dim ≼ₐ[c.d] 1) :
    ∃ Y : Deck n J → I → V.Flag, DAG c r a b X Y := by
  classical
  let z : J := Classical.ofNonempty
  obtain ⟨y,h⟩ := Cast.run c w z (policy n r a) (policy n r b) X lX bX vol
  have := h.lic
  have step := h.step
  have p (d : Op I J) t x j i : policy n r d t x j i = if r i = t+1 then d i j else i :=
    by (suffices q0 : ∀ {x29 : Type}, ∀ {x30 : Type}, ∀ {x31 : ℕ}, ∀ (x32 : x29 → ℕ), ∀ (x33 : x29 → x30 → x29), ∀ (x34 : ℕ), ∀ (x35 : Fin x31 → x30), ∀ (x36 : x30), ∀ (x37 : x29), @Eq x29 ((fun t x j i =>
          if x32 i = t + 1 then x33 i j else i) x34 x35 x36 x37) (@ite x29 (@Eq ℕ (x32 x37) (@HAdd.hAdd ℕ ℕ ℕ _ x34 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Classical.propDecidable (@Eq ℕ (x32 x37) (@HAdd.hAdd ℕ ℕ ℕ _ x34
          (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) (x33 x37 x36) x37) from (by
           set_option backward.isDefEq.respectTransparency false in
           let q4 := GermKit.U.standard Type
           let q15 := Arr I (fixed ℕ)
           let q42 := Arr J (Arr I I)
           let q43 := Arr (Deck n J) q42
           let q44 := ieval (policy n r d) t
           let q45 := ieval q44 x
           let q46 := ieval q45 j
           have q108 := fun (q59 : ShelfModel.Stage) => have q106 := (fun (q60 : ShelfModel.Sample → Type) (q61 : Rep q59 I q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q60
             (@Transfer.Prog.models_empty q59) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q62 (@Transfer.tr_std q59 Type ℕ) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ =>
             ρ.1.2 → ρ.2) _ _ q63 :); have q105 := (fun (q65 : Reidx q59) (q66 : (i : ShelfModel.Sample) → q60 (q65.run i) → ℕ) (q67 : Rep q65.stage r q66) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q60
             (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q61 q65) :); have q103 := (fun (q68 : ShelfModel.Sample → Type) (q69 : Rep q65.stage J q68) => have q71 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) q4 _ J _ q68 (@Transfer.Prog.models_empty q65.stage) q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q60 (q65.run i)) q71 (Rep.reidx q61 q65) :);
             have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr J I) _ (fun i => q68 i → q60 (q65.run i)) q70 q73 :);
             have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q102 := (fun (q76 : Reidx q65.stage) (q77 : (i : ShelfModel.Sample) → q60 (q65.run (q76.run i)) → q68 (q76.run i) → q60 (q65.run (q76.run i)))
             (q78 : Rep q76.stage d q77) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q76.stage) (@Transfer.tr_std q76.stage Type ℕ) :);
             have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q68 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q69 q76) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
             (Arr I I) _ (fun i => q60 (q65.run (q76.run i)) → q60 (q65.run (q76.run i))) q92 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
             (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q61 q65) q76)) (Rep.reidx (Rep.reidx q61 q65) q76))) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q100 := (fun
             (q79 : ShelfModel.Sample → ℕ) (q80 : Rep q76.stage n q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q79 (@Transfer.Prog.models_empty q76.stage) q80 :); have q82 := (Transfer.Prog.models_push _
             (fun ρ => Type) q4 _ J _ (fun i => q68 (q76.run i)) q81 (Rep.reidx q69 q76) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q60 (q65.run (q76.run i))) q82 (Rep.reidx (Rep.reidx q61 q65) q76) :);
             have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) q15 _ r _ (fun i => q66 (q76.run i)) q83 (Rep.reidx q67 q76) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → ρ.1.2)
             (Op I J) _ d _ q77 q84 q78 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q81 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q79 i))
             (@Transfer.Prog.models_empty q76.stage) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q68 (q76.run i)) q88 (Rep.reidx q69 q76) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ =>
             ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Deck n J) _ (fun i => Fin (q79 i) → q68 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) q90 :);
             have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => q68 (q76.run i) → q60 (q65.run (q76.run i)) → q60 (q65.run (q76.run i))) q91 q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ =>
             ρ.1.2 → ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q43 _ (fun i => (Fin (q79 i) → q68 (q76.run i)) → q68 (q76.run i) → q60 (q65.run (q76.run i)) → q60 (q65.run (q76.run i))) q86 q96 :);
             have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :); have q99 := (@Transfer.Prog.fits q76.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (ρ.2 → ℕ)) × (ρ.1.2 → ρ.1.1.2 → ρ.1.2))
             (fun ρ => ℕ → (Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) → ρ.1.1.1.2 → ρ.1.1.2 → ρ.1.1.2) (fun ρ t x j i => if ρ.1.2 i = t + 1 then ρ.2 i j else i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (ρ.2 → ℕ))
             (fun ρ => ρ.1.2 → ρ.1.1.2 → ρ.1.2) (Op I J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => ρ.2 → ℕ) q15 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4
             (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) I) r) d) (Policy n I J) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q79 i⟩, q68 (q76.run i)⟩, q60
             (q65.run (q76.run i))⟩, q66 (q76.run i)⟩, q77 i⟩) q85 q98 :); (Transfer.doneBase q76.stage _ q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76.stage Type ℕ) q100 :) :); (Transfer.discharge _ _
             (Op I J) _ _ q75 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage (Type 1) Type) q103 :) :); (Transfer.discharge _ _ q15 _ _ q64 q105 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q106 :)
           let q130 := t + 1
           have q131 := @ite_internal I (ieval r i = q130) (LinearOrder.toDecidableEq (ieval r i) q130) (ieval (ieval d i) j) i
           have q132 := @icond._proof_1 I (truthData (ieval r i = q130)) (ieval (ieval d i) j) i
           have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
             have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q9 (@Transfer.tr_std q1 Type ℕ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q168 := (fun
             (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q166 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 n q7) => have q165 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → ℕ)
             (q14 : Rep q12.stage r q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q17 := (Transfer.Prog.models_push _
             (fun ρ => Type) q4 _ J _ (fun i => q5 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q6 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run i)) q17
             (Rep.reidx q3 q12) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr J I) _ (fun i => q5 (q12.run i) → q2
             (q12.run i)) q16 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q164 := (fun (q22 : Reidx q12.stage) (q23 : (i : ShelfModel.Sample) → q2 (q12.run (q22.run i)) → q5 (q12.run
             (q22.run i)) → q2 (q12.run (q22.run i))) (q24 : Rep q22.stage d q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q12.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage)
             (Rep.reidx (Rep.reidx q8 q12) q22) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q7 (q12.run (q22.run i))))
             (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q12.run (q22.run i))) q29 (Rep.reidx (Rep.reidx q6 q12) q22) :);
             have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q162 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q22.stage t q25) => have q161 := (fun (q32 : Reidx q22.stage)
             (q33 : (i : ShelfModel.Sample) → Fin (q7 (q12.run (q22.run (q32.run i)))) → q5 (q12.run (q22.run (q32.run i)))) (q34 : Rep q32.stage x q33) => have q159 := (fun (q35 : Reidx q32.stage) (q36 : (i : ShelfModel.Sample) → q5
             (q12.run (q22.run (q32.run (q35.run i))))) (q37 : Rep q35.stage j q36) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q22) q32) q35 :); have q158 := (fun (q39 : Reidx q35.stage)
             (q40 : (i : ShelfModel.Sample) → q2 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) (q41 : Rep q39.stage i q40) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q22.run (q32.run
             (q35.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ I _ q38 q39) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q22.run (q32.run (q35.run
             (q39.run i)))))) q47 (Rep.reidx q38 q39) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q12.run (q22.run (q32.run
             (q35.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q22) q32) q35) q39) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) q4 _ (Arr I I) _ (fun i => q2 (q12.run (q22.run (q32.run (q35.run (q39.run i))))) → q2 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) q50 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
             (fun i => q7 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx q8 q12) q22) q32) q35) q39) :);
             have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q7 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))))
             (@Transfer.Prog.models_empty q39.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) q54 (@Rep.reidx _ q4 _ J _
             (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q22) q32) q35) q39) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
             (Deck n J) _ (fun i => Fin (q7 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) → q5 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) q56 :);
             have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => q5 (q12.run (q22.run (q32.run (q35.run (q39.run i))))) → q2 (q12.run (q22.run (q32.run (q35.run (q39.run i))))) → q2 (q12.run (q22.run (q32.run
             (q35.run (q39.run i)))))) q57 (@Transfer.Prog.rep_readType _ _ _ _ _ q51) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) q52
             (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q22) q32) q35) q39) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q22.run (q32.run (q35.run
             (q39.run i)))))) q109 (Rep.reidx q38 q39) :); have q111 := (Rep.reidx (@Rep.reidx _ q15 _ r _ (@Rep.reidx _ q15 _ r _ (@Rep.reidx _ q15 _ r q13 q14 q22) q32) q35) q39 :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
             ρ.2 → ℕ) q15 _ r _ (fun i => q13 (q22.run (q32.run (q35.run (q39.run i))))) q110 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → ρ.1.2) (Op I J) _ d _ (fun i => q23 (q32.run (q35.run
             (q39.run i)))) q112 (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q23 q24 q32) q35) q39) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q108) _ q113 :);
             have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std q39.stage Type ℕ) :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) q4 _ q43 _ (fun i => (Fin (q7 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) → q5 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) → q5 (q12.run (q22.run (q32.run (q35.run (q39.run i))))) → q2 (q12.run (q22.run
             (q32.run (q35.run (q39.run i))))) → q2 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) q115 (@Transfer.Prog.rep_readType _ _ _ _ _ q58) :); have q117 := (@Transfer.Prog.models_push q39.stage
             ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) q43) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty
             (fixed ℕ)) q43) (policy n r d) (fun i => ⟨⟨PUnit.unit, ℕ⟩, (Fin (q7 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) → q5 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) → q5 (q12.run (q22.run (q32.run (q35.run
             (q39.run i))))) → q2 (q12.run (q22.run (q32.run (q35.run (q39.run i))))) → q2 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))⟩) (fun i t x j i_1 => if q13 (q22.run (q32.run (q35.run (q39.run i)))) i_1 = t + 1 then q23
             (q32.run (q35.run (q39.run i))) i_1 j else i_1) q116 q114 :); have q118 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q32) q35) q39 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ t _ (fun i => q25
             (q32.run (q35.run (q39.run i)))) q117 q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q43 (policy n r d) t) _ q119 :); have q121 := (@Transfer.Prog.models_push q39.stage
             ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q43 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Deck n J)) q42) q44
             (fun i => ⟨⟨PUnit.unit, Fin (q7 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) → q5 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))⟩, q5 (q12.run (q22.run (q32.run (q35.run (q39.run i))))) → q2 (q12.run (q22.run
             (q32.run (q35.run (q39.run i))))) → q2 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))⟩) (fun i x j i_1 => if q13 (q22.run (q32.run (q35.run (q39.run i)))) i_1 = q25 (q32.run (q35.run (q39.run i))) + 1 then q23 (q32.run
             (q35.run (q39.run i))) i_1 j else i_1) q58 q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Deck n J) _ x _ (fun i => q33 (q35.run (q39.run i))) q121 (@Rep.reidx _ _ _ x _
             (@Rep.reidx _ _ _ x q33 q34 q35) q39) :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Deck n J) q42 q44 x) _ q122 :); have q124 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
             (fun ρ => ρ.1.2 → ρ.2) q42 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) (Arr I I)) q45 (fun i => ⟨⟨PUnit.unit, q5 (q12.run (q22.run
             (q32.run (q35.run (q39.run i)))))⟩, q2 (q12.run (q22.run (q32.run (q35.run (q39.run i))))) → q2 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))⟩) (fun i j i_1 => if q13 (q22.run (q32.run (q35.run (q39.run i)))) i_1 = q25
             (q32.run (q35.run (q39.run i))) + 1 then q23 (q32.run (q35.run (q39.run i))) i_1 j else i_1) q51 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ (fun i => q36 (q39.run i)) q124
             (@Rep.reidx _ J _ j q36 q37 q39) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (Arr I I) q45 j) _ q125 :); have q127 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
             (fun ρ => ρ.1.2 → ρ.2) (Arr I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) I) q46 (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q22.run
             (q32.run (q35.run (q39.run i)))))⟩, q2 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))⟩) (fun i i_1 => if q13 (q22.run (q32.run (q35.run (q39.run i)))) i_1 = q25 (q32.run (q35.run (q39.run i))) + 1 then q23 (q32.run
             (q35.run (q39.run i))) i_1 (q36 (q39.run i)) else i_1) q48 q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q40 q127 q41 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _
             (@ieval._proof_1 I I q46 i) _ q128 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q47 (@Transfer.tr_std q39.stage Type ℕ) :); have q134 := (Transfer.Prog.models_push _ (fun ρ =>
             ρ.1.2 → ρ.2) q15 _ r _ (fun i => q13 (q22.run (q32.run (q35.run (q39.run i))))) q133 q111 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q40 q134 q41 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _
             (@ieval._proof_1 I (fixed ℕ) r i) _ q135 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
             (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty q39.stage) q118) (@Transfer.tr_std _ ℕ _)) :); have q138 := (Transfer.rep_truthData _ _ (Transfer.tr_eq _ _ (ieval r i) _ _ _ q136 q137) :);
             have q139 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (ieval r i = q130)) _ (fun i => q13 (q22.run (q32.run (q35.run (q39.run i)))) (q40 i) = q25 (q32.run (q35.run (q39.run i))) + 1) q47 q138 :);
             have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr J I) _ (fun i => q5 (q12.run (q22.run (q32.run (q35.run (q39.run i))))) → q2 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))) q47
             (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ q50 (Rep.reidx q38 q39))) :); have q141 := (Rep.reidx (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q23 q24 q32) q35) q39 :);
             have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (Arr J I)) _ d _ (fun i => q23 (q32.run (q35.run (q39.run i)))) q140 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ =>
             ρ.1.1.2) I _ i _ q40 q142 q41 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (Arr J I) d i) _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q22.run
             (q32.run (q35.run (q39.run i)))))) q50 (Rep.reidx q38 q39) :); have q146 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr J I) (Transfer.Prog.push
             ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) I) (ieval d i) (fun i => ⟨⟨PUnit.unit, q5 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))⟩, q2 (q12.run
             (q22.run (q32.run (q35.run (q39.run i)))))⟩) (fun i => q23 (q32.run (q35.run (q39.run i))) (q40 i)) q145 q144 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ (fun i => q36 (q39.run i)) q146
             (@Rep.reidx _ J _ j q36 q37 q39) :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I (ieval d i) j) _ q147 :); have q149 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Prop)
             (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (truthData (ieval r i = q130))) (ieval (ieval d i) j)
             (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q22.run (q32.run (q35.run (q39.run i)))))⟩, q13 (q22.run (q32.run (q35.run (q39.run i)))) (q40 i) = q25 (q32.run (q35.run (q39.run i))) + 1⟩) (fun i => q23 (q32.run (q35.run (q39.run i)))
             (q40 i) (q36 (q39.run i))) q139 q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q40 q149 q41 :); have q151 := (Transfer.rep_rewrite _ _ _ q131 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q132 _ q150) :);
             have q156 : (∀ (q152 : ShelfModel.Sample), @Eq (q2 (q12.run (q22.run (q32.run (q35.run (q39.run q152)))))) ((fun t x j i => if q13 (q22.run (q32.run (q35.run (q39.run q152)))) i = t + 1 then q23 (q32.run (q35.run
               (q39.run q152))) i j else i) (q25 (q32.run (q35.run (q39.run q152)))) (q33 (q35.run (q39.run q152))) (q36 (q39.run q152)) (q40 q152)) (@ite (q2 (q12.run (q22.run (q32.run (q35.run (q39.run q152)))))) (q13 (q22.run (q32.run
               (q35.run (q39.run q152)))) (q40 q152) = q25 (q32.run (q35.run (q39.run q152))) + 1) (Classical.propDecidable (q13 (q22.run (q32.run (q35.run (q39.run q152)))) (q40 q152) = q25 (q32.run (q35.run (q39.run q152))) + 1)) (q23
               (q32.run (q35.run (q39.run q152))) (q40 q152) (q36 (q39.run q152))) (q40 q152))) := (fun (q152 : ShelfModel.Sample) => let q153 := (q32.run (q35.run (q39.run q152)) :); let q154 := (q12.run (q22.run q153) :); (@q0 (q2 q154)
             (q5 q154) (q7 q154) (q13 (q22.run q153)) (q23 q153) (q25 q153) (q33 (q35.run (q39.run q152))) (q36 (q39.run q152)) (q40 q152) :) :); have q157 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (ieval q46 i) _ _ _ q129 q151) q156 :);
             (Transfer.doneBase q39.stage _ q157 :) :); (Transfer.discharge _ _ _ _ _ q38 q158 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q22) q32) q159 :) :); (Transfer.discharge _ _
             (Deck n J) _ _ q31 q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage Type ℕ) q162 :) :); (Transfer.discharge _ _ (Op I J) _ _ q21 q164 :) :); (Transfer.discharge _ _ q15 _ _ q11 q165 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q168 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q170 :)
           exact Transfer.doneClose _ _ q172); rename_i qc0; clear n I J run qc0 w r a b X lX bX z y h this step d t x j i; intro I J n r d t x j i); congr!
  simp only [p] at step
  have fixed x t j i (tn : t < n) (l : r i ≤ t) :
      y (t+1) (write x t j) i = y t x i := by
    have : r i ≠ t+1 := by (suffices q0 : ∀ {x32 : Type}, ∀ (x33 : x32 → ℕ), ∀ (x34 : x32), ∀ (x35 : ℕ), (x33 x34 ≤ x35) → @Not (@Eq ℕ (x33 x34) (@HAdd.hAdd ℕ ℕ ℕ _ x35 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q4 (@Transfer.tr_std q1 Type ℕ) :);
                                 have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q42 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℕ) (q9 : Rep q7.stage r q8) => have q40 := (fun
                                 (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage i q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
                                 (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                 (fixed ℕ) _ (fun i => ℕ) q15 (@Transfer.tr_std q10.stage Type ℕ) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ r _ (fun i => q8 (q10.run i)) q16
                                 (Rep.reidx q9 q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q11 q17 q12 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) r i) _ q18 :);
                                 have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval r i) _ (fun i => q8 (q10.run i) (q11 i)) (@Transfer.Prog.models_empty q10.stage) q19 :); have q38 := (fun
                                 (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q10.stage t q13) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q13 q20 q14 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                 ρ.1.2 ≤ ρ.2) _ _ q21 :); have q37 := (fun (q23 : Reidx q10.stage) (q24 : ∀ (i : ShelfModel.Sample), q8 (q10.run (q23.run i)) (q11 (q23.run i)) ≤ q13 (q23.run i)) => have q25 := (Transfer.Prog.models_push _
                                 (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q10.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q23) :);
                                 have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q25 (@Transfer.tr_std q23.stage Type ℕ) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                 ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ r _ (fun i => q8 (q10.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q9 q10) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q11
                                 (q23.run i)) q27 (Rep.reidx q12 q23) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) r i) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
                                 (fun i => q13 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q14 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q30
                                 (@Transfer.tr_std q23.stage ℕ 1) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q31 :); have q33 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _
                                 (ieval r i) _ _ _ q29 q32) :); have q35 := (fun (q34 : ShelfModel.Sample) => q0 _ _ _ (q24 q34) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q33 q35) :) :);
                                 (Transfer.dischargeProof _ _ _ l _ q22 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q38 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q40 :) :);
                                 (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q6 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :)
                               exact Transfer.doneClose _ _ q46); clear I run r a b X lX bX y h this p step t i tn l; intro I r i t l); omega
    rw [step t tn,if_neg this,if_neg this,mid_self]
  have eq t x i (le : t ≤ n) (l : r i ≤ t) : y n x i = y t x i := by
    refine flag_const (fun s => y s x i) (by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (this J_1) ‹Plot x_1›) (legal_auto x J_1)) (legal_auto i J_1)) le (by 
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q4 : Tropic.Kit := { K := NSA.Obj.El (NSA.fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                            let q5 := Tropic.Step.one q4
                                                            have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                            let q8 := Tropic.Step.two q4
                                                            let q9 : (Hy ℝ) := hnatCast c.L
                                                            have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q9 q5) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                            let q11 : (Hy ℝ) := hnatCast c.g
                                                            have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q11 q5) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                                            let q13 := q9 * q11
                                                            have q14 := Tropic.Step.prod_nz q4 q9 q11 q13 rfl (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                            let q15 : (Hy ℝ) := hnatCast (Clock.t c)
                                                            let q16 : (Hy ℝ) := hnatCast (Clock.q c)
                                                            let q17 := Tropic.Op.sub q4 q11 q9
                                                            let q18 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => hnatCast n) fun h => q15))
                                                                                               (Tropic.fork q4 3 (fun h => q9) (Tropic.fork q4 4 (fun h => q11) fun h => q13))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h =>
                                                              Tropic.Step.cost q4 q9) (Tropic.fork q4 7 (fun h => q16) fun h => Tropic.Step.cost q4 q16)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Scale.v G) fun h => Tropic.Step.cost q4
                                                              (Scale.v G)) (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 q15 q13) fun h => q17))) }
                                                            have q19 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q18 3 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q13 19 rfl rfl)
                                                              (@Eq.refl (NSA.Obj.El (NSA.fixed ℝ)) q13) q14
                                                            let q20 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v G) q9) q16
                                                            have q21 := Tropic.spot_intro q4 q18 1 (hnatCast n) 19 rfl rfl
                                                            have q26 := Tropic.Mag.leftMark q4 q20 (Tropic.Mag.join q4 (Scale.v G) q9) q16 (Tropic.Mag.rootMark q4 q20)
                                                            have q27 := Tropic.spot_intro q4 q18 6 (Tropic.Step.cost q4 q9) 19 rfl rfl
                                                            have q28 := Tropic.Mag.marked _ _ _ _ _ q27 (Tropic.Mag.rightMark _ _ _ _ q26)
                                                            have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q28 2) _ (@Tropic.Mag.times q4 q18 q20 _ (@Tropic.Mag.weak q4 q18 q20 q8 q9 _
                                                              (Tropic.spot_intro q4 q18 3 q9 19 rfl rfl) _ _ q27 (@Tropic.Step.cost_lb q4 q9) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q4 q20)) 2)
                                                            have q32 := Tropic.spot_intro q4 q18 11 (Tropic.Op.sub q4 q15 q13) 19 rfl rfl
                                                            have q33 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q15 q13) (@Clock.t_trigger G c))
                                                            have q46 := @Iff.mp _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 q11 q9) (@And.right _ _ (@Clock.g_trigger G c))
                                                            have q47 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q18 12 q17 19 rfl rfl) q46
                                                            have q52 := fun (q50 : Tropic.Good q4 true true q11) => have q51 := (Tropic.Step.sign_zero q4 q11 (trop_hnatCast c.g) q50 :); (Tropic.Step.cmp_z _ _ _ _ q12 q51 :)
                                                            have q54 := fun (q44 : ¬Tropic.Cmp q4 q8 q11 q9) => have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 3 q9 19 rfl rfl) q44 :);
                                                              have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q47 :);
                                                              have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q18 _ q11 _ (@Tropic.Lin.radd q4 q18 q17 _ (@Tropic.spot_intro q4 q18 12 q17 19 rfl rfl) q9 _
                                                              (Tropic.spot_intro q4 q18 3 q9 19 rfl rfl) q11 _ (Tropic.spot_intro q4 q18 4 q11 19 rfl rfl) (@Tropic.Op.subRow q4 q11 q9))) _ q48 :);
                                                              (Tropic.Lin.finish q4 q18 true q11 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q4 q18 4 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) q49 0 (@Tropic.checked q4 q18 _ 19 rfl rfl) q52 :)
                                                            have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q9 19 rfl rfl) (Classical.byContradiction q54)
                                                              (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q4 q20)
                                                            have q57 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl
                                                            have q59 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 0 q5 19 rfl rfl)
                                                            have q60 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q18 8 _ 19 rfl rfl) (@Tropic.Mag.rightMark q4 q20 _ q16 (Tropic.Mag.rootMark q4 q20))
                                                            have q61 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q16 q5) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                            have q62 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q4 q18 7 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 8 _ 19 rfl rfl) (Tropic.Step.cost_lb q4 q16)
                                                              (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.twoMark q4 q20)
                                                            have q63 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q59) _ (Tropic.Mag.plus _ _ _ _ q60 _ q62)
                                                            have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q18 7 q16 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                              (@Clock.L_trigger G c))) q7 _ q63 (@Tropic.checked q4 q18 _ 19 rfl rfl)
                                                            have q65 := Tropic.spot_intro q4 q18 9 (Scale.v G) 19 rfl rfl
                                                            have q66 := Tropic.spot_intro q4 q18 10 (Tropic.Step.cost q4 (Scale.v G)) 19 rfl rfl
                                                            have q67 := Tropic.Mag.marked _ _ _ _ _ q66 (Tropic.Mag.leftMark _ _ _ _ q26)
                                                            have q68 := @Iff.mp _ (¬Tropic.Cmp q4 q16 (Scale.v G) q5) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                            have q69 := Tropic.Mag.weak _ _ _ q8 _ _ q65 _ _ q66 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q4 q20)
                                                            have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q59) _ (Tropic.Mag.plus _ _ _ _ q67 _ q69)
                                                            have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q5 19 rfl rfl) _ _ q65 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))) q7 _ q70
                                                              (@Tropic.checked q4 q18 _ 19 rfl rfl)
                                                            have q73 := fun (q1 : ¬Scale.Mod G (hnatCast n)) => have q22 := (Tropic.Step.cmp_z q4 (Scale.v G) (hnatCast n) q5 q1 :); have q23 := (Tropic.Mag.weak q4 q18 q20 q8 (hnatCast n)
                                                              (Tropic.Pack.spot (Nat.pow 19 1)) q21 q15 (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q4 q18 2 q15 19 rfl rfl) w q22 (Tropic.Mag.twoMark q4 q20) :);
                                                              have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.ofUnit _ _ q20 _ q19) :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                                                              (@Tropic.spot_intro q4 _ 0 q5 19 rfl rfl))) _ q24 :); have q39 := (fun (q36 : Tropic.Good q4 true true q15) => have q37 := (Tropic.Step.sign_zero q4 q15 (trop_hnatCast
                                                              (Clock.t c)) q36 :); (Tropic.Step.cmp_link q4 q8 (hnatCast n) q15 w q22 q37 :) :); have q41 := (fun (q30 : ¬Tropic.Cmp q4 q8 q15 q13) =>
                                                              have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 5 q13 19 rfl rfl) q30 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 19 5))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q32 q33) :); have q35 := (Tropic.Lin.plus _ _ _ _ _
                                                              (@Tropic.Lin.ofZero q4 q18 _ q15 _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 11 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q18 5 q13 19 rfl rfl) q15 _
                                                              (Tropic.spot_intro q4 q18 2 q15 19 rfl rfl) (@Tropic.Op.subRow q4 q15 q13))) _ q34 :); (Tropic.Lin.finish q4 q18 true q15 true (Tropic.Pack.spot (Nat.pow 19 2))
                                                              (Tropic.spot_intro q4 q18 2 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 5)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 19 11))))) q35 0 (@Tropic.checked q4 q18 _ 19 rfl rfl) q39 :) :); have q42 := (Tropic.Step.cmp_link q4 q8 (hnatCast n) q15 w q22 :);
                                                              have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q13 19 rfl rfl) (Classical.byContradiction q41) q42
                                                              (Tropic.Mag.twoMark q4 q20) :); have q56 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q43 _ q55) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                              (Tropic.spot_intro q4 q18 0 q5 19 rfl rfl) _ _ q21 q1 q7 _ (Tropic.Mag.plus _ _ _ _ q25 _ q56) q57 :); have q72 := (Tropic.Mag.joinOut _ _ _ _
                                                              (Tropic.Mag.joinOut _ _ _ _ q58 q64) q71 :); (Tropic.Mag.finish _ _ q72 :)
                                                            exact Classical.byContradiction q73)) ?_
    intro s ts sn
    simpa only [write_get] using fixed x s (get z x s) i sn (l.trans ts)
  refine ⟨y n,by exact fun I_1 => Plot.app (this I_1) (legal_auto n I_1),h.within n,?_,?_,?_⟩
  · intro x i e
    rw [eq 0 x i (by (suffices q0 : ∀ {x30 : ℕ}, @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x30 from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q9 := (fun
                           (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :);
                           have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => @q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                         exact Transfer.doneClose _ _ q11); clear n run w y h this p step fixed eq x; intro n); omega) e.le]
    exact h.zero x i

  · intro x t j i tn l
    rw [eq (t+1) _ _ (by (suffices q0 : ∀ (x33 : ℕ), ∀ {x34 : ℕ}, (x33 < x34) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x33 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x34 from (by
                             set_option backward.isDefEq.respectTransparency false in
                             have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ t _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ n _ q4 q6 q5 :);
                               have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                               have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _
                               (fun ρ => ℕ) (NSA.fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q12 :);
                               have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (t + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                               (NSA.fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun
                               (q17 : ShelfModel.Sample) => q0 _ (q10 q17)) :); (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ tn _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _
                               (@Transfer.tr_std q1 Type ℕ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                             exact Transfer.doneClose _ _ q24); clear n run w y h this p step fixed eq x t tn l; intro t n tn); omega) (by 
                                                         (suffices q0 : ∀ {x33 : Type}, ∀ (x34 : x33 → ℕ), ∀ (x35 : x33), ∀ (x36 : ℕ), (x34 x35 ≤ x36) → @LE.le ℕ _ (x34 x35) (@HAdd.hAdd ℕ ℕ ℕ _ x36 (@OfNat.ofNat ℕ
                                                            (nat_lit 1) One.toOfNat1)) from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.fixed ℕ) _
                                                               (fun i => ℕ) q4 (@Transfer.tr_std q1 Type ℕ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q44 := (fun (q7 : Reidx q1)
                                                               (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℕ) (q9 : Rep q7.stage r q8) => have q42 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i)))
                                                               (q12 : Rep q10.stage i q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q10.run i)))
                                                               (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                               (NSA.fixed ℕ) _ (fun i => ℕ) q15 (@Transfer.tr_std q10.stage Type ℕ) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (NSA.fixed ℕ)) _ r _ (fun i => q8
                                                               (q10.run i)) q16 (Rep.reidx q9 q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q11 q17 q12 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                                               (@ieval._proof_1 I (NSA.fixed ℕ) r i) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (ieval r i) _ (fun i => q8 (q10.run i) (q11 i))
                                                               (@Transfer.Prog.models_empty q10.stage) q19 :); have q40 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q10.stage t q13) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               ℕ) (NSA.fixed ℕ) _ t _ q13 q20 q14 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q39 := (fun (q23 : Reidx q10.stage)
                                                               (q24 : ∀ (i : ShelfModel.Sample), q8 (q10.run (q23.run i)) (q11 (q23.run i)) ≤ q13 (q23.run i)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q10.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q23) :);
                                                               have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NSA.fixed ℕ) _ (fun i => ℕ) q25 (@Transfer.tr_std q23.stage Type ℕ) :);
                                                               have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (NSA.fixed ℕ)) _ r _ (fun i => q8 (q10.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q9 q10) q23) :);
                                                               have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q11 (q23.run i)) q27 (Rep.reidx q12 q23) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                                                               (@ieval._proof_1 I (NSA.fixed ℕ) r i) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (ieval r i) _ (fun i => q8 (q10.run (q23.run i)) (q11
                                                               (q23.run i))) (@Transfer.Prog.models_empty q23.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ t _ (fun i => q13 (q23.run i))
                                                               (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q14 q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ 1 _ (fun i => 1) q31
                                                               (@Transfer.tr_std q23.stage ℕ 1) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q32 :); have q34 := (Transfer.Prog.models_push _
                                                               (fun ρ => ℕ) (NSA.fixed ℕ) _ (t + 1) _ (fun i => q13 (q23.run i) + 1) q30 q33 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q37 := (fun
                                                               (q36 : ShelfModel.Sample) => q0 _ _ _ (q24 q36) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q35 q37) :) :); (Transfer.dischargeProof _ _ _ l _ q22 q39 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q40 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q42 :) :); (Transfer.discharge _ _ (Arr I
                                                               (NSA.fixed ℕ)) _ _ q6 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
                                                             exact Transfer.doneClose _ _ q48); clear I run r a b X lX bX y h this p step fixed eq t i tn l; intro I r i t l); omega),
      fixed x t j i tn l, eq t x i tn.le l]
  · intro x t j i tn e u v
    rw [eq (t+1) _ _ (by (suffices q0 : ∀ (x35 : ℕ), ∀ {x36 : ℕ}, (x35 < x36) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x35 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x36 from (by
                             set_option backward.isDefEq.respectTransparency false in
                             have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ t _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ n _ q4 q6 q5 :);
                               have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                               have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _
                               (fun ρ => ℕ) (NSA.fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q12 :);
                               have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (t + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                               (NSA.fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun
                               (q17 : ShelfModel.Sample) => q0 _ (q10 q17)) :); (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ tn _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _
                               (@Transfer.tr_std q1 Type ℕ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                             exact Transfer.doneClose _ _ q24); clear n run w y h this p step fixed eq x t tn e u v; intro t n tn); omega) e.le,
      step t tn, if_pos e, if_pos e, eq t x _ tn.le u, eq t x _ tn.le v]

end OAI.NumberTheory.EllipticRank.SAM
