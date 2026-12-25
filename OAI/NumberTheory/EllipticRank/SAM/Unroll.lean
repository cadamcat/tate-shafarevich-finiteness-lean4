-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.Join

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Classical
variable {n : ℕˢ} {I J : NSA.Obj.{0}}
namespace Tree

def Path (n : ℕˢ) (J : NSA.Obj.{0}) : NSA.Obj.{0} :=
  Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
    (ρ : (_ : PUnit.{1}) × Type) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n)

theorem small {n} {J : NSA.Obj.{0}} [HFinite J]
    (m : G.Mod (((hcard J * 2 + 1)^n : ℕˢ) : ℝˢ)) : G.Small (Path n J) := by
  have f : IsHFinite J := Fact.out
  obtain ⟨fi,h⟩ : IsHFinite (Path n J) ∧ hcard (Path n J) ≤ (hcard J * 2 + 1)^n := by
    (suffices q0 : ∀ {J : Type}, Finite J → ∀ {n : ℕ}, Finite { l : List (J × Bool) // List.length l ≤ n } ∧ Nat.card { l : List (J × Bool) // List.length l ≤ n } ≤ (Nat.card J * Nat.cast (nat_lit 2) + OfNat.ofNat (nat_lit 1)) ^ n from (by
        set_option backward.isDefEq.respectTransparency false in
        have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q14 := hcard J * 2
        let q15 := q14 + 1
        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q35 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Finite (q2 (q4.run i))) =>
          have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
          (hcard._proof_1 J) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q17 :); have q19 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q18 (@Transfer.tr_std q4.stage ℕ (Nat.cast 2)) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (hcard J) 2) _ q19 :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => Nat.card (q2 (q4.run i)) * Nat.cast 2) (@Transfer.Prog.models_empty q4.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ 1 _ (fun i => 1) q21 (@Transfer.tr_std q4.stage ℕ 1) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q14 1) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q15 _ (fun i => Nat.card (q2 (q4.run i)) * Nat.cast 2 + 1) (@Transfer.Prog.models_empty q4.stage) q23 :); have q33 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q4.stage n q6) =>
          have q8 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ q6 (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ J q2 q3 q4)) q7) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Path n J) _ (fun
          (i : ShelfModel.Sample) => { l : List (q2 (q4.run i) × Bool) // List.length l ≤ q6 i }) (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q9 :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Path n J)) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Path n J)) _ (fun (i : ShelfModel.Sample) =>
          Nat.card { l : List (q2 (q4.run i) × Bool) // List.length l ≤ q6 i }) (@Transfer.Prog.models_empty q4.stage) q11 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q6 q24 q7 :);
          have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q15 n) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q15 ^ n) _ (fun i => (Nat.card (q2
          (q4.run i)) * Nat.cast 2 + 1) ^ q6 i) q12 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q29 := (Transfer.tr_and (IsHFinite (Path n J)) _ _ _ q10 q28 :); have q31 := (fun
          (q30 : ShelfModel.Sample) => @q0 _ (q5 q30) (q6 q30) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q33 :) :);
          (Transfer.dischargeProof _ _ _ f _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3)) q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :)
        exact Transfer.doneClose _ _ q39); rename_i qc0; clear n J qc0 m f; intro J f n)
    let E (l : {l : List (J × Bool) // l.length ≤ n}) (i : Fin n) := l.val[i.val]?
    have inj : Function.Injective E := by
      intro x y h; apply Subtype.ext; apply List.ext_getElem?; intro i
      by_cases a : i < n
      · exact congrFun h ⟨i,a⟩
      · have : n ≤ i := by omega
        rw [List.getElem?_eq_none (x.2.trans this), List.getElem?_eq_none (y.2.trans this)]
    refine ⟨Finite.of_injective E inj, (Nat.card_le_card_of_injective E inj).trans ?_⟩
    simp [Nat.card_fun, Nat.card_prod]
  exact ⟨⟨fi⟩, by (set_option backward.isDefEq.respectTransparency false in
                   let q2 : (Hy ℝ) := hnatCast (hcard (Path n J))
                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                   let q6 := Tropic.Step.one q5
                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q11 : (Hy ℝ) := hnatCast ((hcard J * 2 + 1) ^ n)
                   let q12 := Tropic.Op.sub q5 q2 q11
                   let q13 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q11) fun h => q12) }
                   have q14 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q2 q11) (@Iff.mpr _ _ (@hnatCast_le ℝ _ _ Real.instIsStrictOrderedRing _ _) h)
                   have q15 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q13 3 q12 7 rfl rfl) q14
                   have q27 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                   have q29 := fun (q1 : ¬Scale.Mod G q2) => have q21 := (fun (q19 : Tropic.Good q5 true true q2) => have q20 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (Path n J))) q19 :); (Tropic.Step.cmp_z q5
                     (Scale.v G) q2 q6 q1 q20 :) :); have q23 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q11) => have q16 := (Tropic.Lin.ofSmall q5 q13 true q2 true q11 (Tropic.Pack.spot (Nat.pow 7 2))
                     (Tropic.spot_intro q5 q13 2 q11 7 rfl rfl) q9 :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q15 :);
                     have q18 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q11 _ (@Tropic.spot_intro q5 _ 2 q11 7 rfl rfl) q2 _
                     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q11))) _ q17 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q18 0 (@Tropic.checked q5 q13 _ 7 rfl rfl) q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q23) (Tropic.Step.cmp_z q5
                     (Scale.v G) q2 q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 7 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 7 rfl rfl) m q24 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                     have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q11 7 rfl rfl) (byContradiction q23) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5
                     (Scale.v G)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :);
                     (Tropic.Mag.finish _ _ q28 :)
                   exact byContradiction q29)⟩

def nil : Path n J := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => { l // List.length l ≤ (delta% ρ.2) }) (fun ρ => ⟨[], ((fun hpb0 => (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q1 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
                           exact of_eq_true (eq_true (@zero_le _ _ _ q1 hpb0.snd))))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ), List.length (α := (delta% (delta% ρ.1).2) × Bool) [] ≤ (delta% ρ.2)) ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) (Path n J) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q8 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
                           have q9 := fun {q7 : ℕ} => eq_true (@zero_le _ _ _ q8 q7)
                           have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                             { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :);
                             have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q10 q5 :); have q12 := (Transfer.Prog.fits _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                             { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ => ⟨[], of_eq_true q9⟩) _ (Path n J) _ q11 q6 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q1 Type ℕ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q15 :)
                           exact Transfer.doneClose _ _ q17))
def len (p : Path n J) : ℕˢ := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) (fun
  (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) => ℕ) (fun
  (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) => List.length (α := (delta% (delta% (delta% ρ.1).1).2) × Bool) (Subtype.val (p := fun (l : List
  ((delta% (delta% (delta% ρ.1).1).2) × Bool)) => List.length l ≤ (delta% (delta% ρ.1).2)) (delta% ρ.2))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
  { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) (Path n J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
  Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) p) (fixed ℕ) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                      have q6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4
                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q12 := (fun (q7 : Reidx q1)
                                      (q8 : (i : ShelfModel.Sample) → { l : List (q2 (q7.run i) × Bool) // List.length l ≤ q4 (q7.run i) }) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun
                                      (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q8 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                      (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q7)) (@Rep.reidx q1 _ _ n q4 q5 q7)) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
                                      List.length ρ.2.val) _ (fixed ℕ) _ q10 (@Transfer.tr_std q7.stage Type ℕ) :); (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.discharge _ _ (Path n J) _ _ q6 q12 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q15 :)
                                    exact Transfer.doneClose _ _ q17))
def cons (j : J) (b : fixed Bool) (p : Path n J) : Path n J :=
  Transfer.Prog.read ((_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) × Bool) (fun ρ => { l // List.length l ≤ (delta% (delta% (delta% (delta% ρ.1).1).1).2) })
    (fun ρ => if h : List.length (delta% (delta% (delta% ρ.1).1).2).val < (delta% (delta% (delta% (delta% ρ.1).1).1).2) then ⟨((delta% (delta% ρ.1).2), (delta% ρ.2)) :: (delta% (delta% (delta% ρ.1).1).2).val, ((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Order.add_one_le_iff _ (List.length hpb0.fst.fst.snd.val) hpb0.fst.fst.fst.snd _ _ _ _ Nat.instNoMaxOrder
       exact Eq.mpr (id (propext q1)) hpb1))) : ∀ (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) × Bool), List.length (delta% (delta% (delta% ρ.1).1).2).val < (delta% (delta% (delta% (delta% ρ.1).1).1).2) → List.length (((delta% (delta% ρ.1).2), (delta% ρ.2)) :: (delta% (delta% (delta% ρ.1).1).2).val) ≤ (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ρ h⟩ else (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Bool) (fixed Bool) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l // List.length l ≤ (delta% ρ.2) }) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => { l // List.length l ≤ (delta% ρ.2) }) (Path n J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) p) j) b) (Path n J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q27 := fun {q19 : ℕ} {q20 : ℕ} [q21 : Preorder ℕ] [q22 : Add ℕ] [q23 : One ℕ] [q24 : SuccAddOrder ℕ] [q25 : @NoMaxOrder ℕ q21.toLT] => propext (@Order.add_one_le_iff _ q19 q20 _ _ _ _ q25)
       have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.rep_readType _ (fun
         (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2
         (@Transfer.Prog.models_empty q1) q3) q5) :); have q33 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → { l : List (q2 (q7.run i) × Bool) // List.length l ≤ q4 (q7.run i) }) (q9 : Rep q7.stage p q8) => have q31 := (fun
         (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage j q11) => have q15 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
         { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
         (@Rep.reidx _ _ _ J _ (Rep.reidx q3 q7) q10)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q1 _ _ n q4 q5 q7) q10)) (@Rep.reidx _ _ _ p q8 q9 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q11 q15 q12 :);
         have q18 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q3 q7) q10)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q1 _ _ n q4 q5 q7) q10)) :); have q29 := (fun (q13 : ShelfModel.Sample → Bool)
         (q14 : Rep q10.stage b q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q13 q16 q14 :); have q28 := (Transfer.Prog.fits _ (fun
         (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) × Bool) => { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun ρ =>
         if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨(ρ.1.2, ρ.2) :: ρ.1.1.2.val, Eq.mpr (id q27) h⟩ else ρ.1.1.2) _ (Path n J) _ q17 q18 :); (Transfer.doneBase q10.stage _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q10.stage Type Bool) q29 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q31 :) :); (Transfer.discharge _ _ (Path n J) _ _ q6 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q36 :)
       exact Transfer.doneClose _ _ q38))
def snoc (p : Path n J) (j : J) (b : fixed Bool) : Path n J :=
  Transfer.Prog.read ((_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) × Bool) (fun ρ => { l // List.length l ≤ (delta% (delta% (delta% (delta% ρ.1).1).1).2) })
    (fun ρ => if h : List.length (delta% (delta% (delta% ρ.1).1).2).val < (delta% (delta% (delta% (delta% ρ.1).1).1).2) then ⟨(delta% (delta% (delta% ρ.1).1).2).val ++ [((delta% (delta% ρ.1).2), (delta% ρ.2))], ((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @List.length_append (hpb0.fst.fst.fst.fst.snd × Bool) hpb0.fst.fst.snd.val ([(hpb0.fst.snd, hpb0.snd)])
       have q2 := @congrArg _ ℕ _ _ (HAdd.hAdd (List.length hpb0.fst.fst.snd.val)) (@zero_add ℕ Nat.instAddMonoid.toAddZeroClass 1)
       have q3 := @congrArg _ (ℕ → Prop) _ _ LE.le (Eq.trans q1 q2)
       have q4 := @Order.add_one_le_iff _ (List.length hpb0.fst.fst.snd.val) hpb0.fst.fst.fst.snd _ _ _ _ Nat.instNoMaxOrder
       have q5 := Eq.trans (congrFun' q3 hpb0.fst.fst.fst.snd) (propext q4)
       exact Eq.mpr (id q5) hpb1))) : ∀ (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) × Bool), List.length (delta% (delta% (delta% ρ.1).1).2).val < (delta% (delta% (delta% (delta% ρ.1).1).1).2) → List.length ((delta% (delta% (delta% ρ.1).1).2).val ++ [((delta% (delta% ρ.1).2), (delta% ρ.2))]) ≤ (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ρ h⟩ else (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Bool) (fixed Bool) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l // List.length l ≤ (delta% ρ.2) }) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => { l // List.length l ≤ (delta% ρ.2) }) (Path n J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) p) j) b) (Path n J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q19 := @Eq.trans Prop
       have q20 := @congrFun' ℕ Prop
       have q21 := @congrArg ℕ (ℕ → Prop)
       have q22 := @Eq.trans ℕ
       have q23 := @congrArg ℕ ℕ
       have q24 := @zero_add ℕ Nat.instAddMonoid.toAddZeroClass 1
       have q33 := fun {q25 : ℕ} {q26 : ℕ} [q27 : Preorder ℕ] [q28 : Add ℕ] [q29 : One ℕ] [q30 : SuccAddOrder ℕ] [q31 : @NoMaxOrder ℕ q27.toLT] => propext (@Order.add_one_le_iff _ q25 q26 _ _ _ _ q31)
       have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q40 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.rep_readType _ (fun
         (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2
         (@Transfer.Prog.models_empty q1) q3) q5) :); have q39 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → { l : List (q2 (q7.run i) × Bool) // List.length l ≤ q4 (q7.run i) }) (q9 : Rep q7.stage p q8) => have q37 := (fun
         (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage j q11) => have q15 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
         { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
         (@Rep.reidx _ _ _ J _ (Rep.reidx q3 q7) q10)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q1 _ _ n q4 q5 q7) q10)) (@Rep.reidx _ _ _ p q8 q9 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q11 q15 q12 :);
         have q18 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q3 q7) q10)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q1 _ _ n q4 q5 q7) q10)) :); have q35 := (fun (q13 : ShelfModel.Sample → Bool)
         (q14 : Rep q10.stage b q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q13 q16 q14 :); have q34 := (Transfer.Prog.fits _ (fun
         (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) × Bool) => { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun
         (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) × Bool) => if h : List.length (α := ρ.1.1.1.1.2 × Bool) (Subtype.val (p := fun (l : List
         (ρ.1.1.1.1.2 × Bool)) => List.length l ≤ ρ.1.1.1.2) ρ.1.1.2) < ρ.1.1.1.2 then ⟨HAppend.hAppend (α := List (ρ.1.1.1.1.2 × Bool)) (Subtype.val (p := fun (l : List (ρ.1.1.1.1.2 × Bool)) =>
         List.length l ≤ ρ.1.1.1.2) ρ.1.1.2) [(ρ.1.2, ρ.2)], Eq.mpr (id (q19 (b := List.length (α := ρ.1.1.1.1.2 × Bool) (Subtype.val (p := fun (l : List (ρ.1.1.1.1.2 × Bool)) => List.length l ≤ ρ.1.1.1.2) ρ.1.1.2) + OfNat.ofNat
         (nat_lit 1) ≤ ρ.1.1.1.2) (q20 (f := LE.le (List.length (HAppend.hAppend (α := List (ρ.1.1.1.1.2 × Bool)) (Subtype.val (p := fun (l : List (ρ.1.1.1.1.2 × Bool)) => List.length l ≤ ρ.1.1.1.2) ρ.1.1.2) [(ρ.1.2, ρ.2)]))) (g := LE.le
         (List.length (α := ρ.1.1.1.1.2 × Bool) (Subtype.val (p := fun (l : List (ρ.1.1.1.1.2 × Bool)) => List.length l ≤ ρ.1.1.1.2) ρ.1.1.2) + OfNat.ofNat (nat_lit 1))) (q21 LE.le (q22 List.length_append (q23 (HAdd.hAdd (List.length
         (α := ρ.1.1.1.1.2 × Bool) (Subtype.val (p := fun (l : List (ρ.1.1.1.1.2 × Bool)) => List.length l ≤ ρ.1.1.1.2) ρ.1.1.2))) q24))) ρ.1.1.1.2) q33)) h⟩ else ρ.1.1.2) _ (Path n J) _ q17 q18 :); (Transfer.doneBase q10.stage _ q34 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type Bool) q35 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q37 :) :); (Transfer.discharge _ _ (Path n J) _ _ q6 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q42 :)
       exact Transfer.doneClose _ _ q44))
def lft : fixed Bool := std false
def rgt : fixed Bool := std true

set_option maxHeartbeats 4000000 in
def tail (p : Path n J) : Path n J := (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l // List.length l ≤ (delta% ρ.2) }) (fun ρ => { l // List.length l ≤ (delta% (delta% ρ.1).2) }) (fun ρ => ⟨List.tail
  (delta% ρ.2).val, ((fun hpb0 => (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q1 := @List.length_tail (hpb0.fst.fst.snd × Bool) hpb0.snd.val
                                           have q2 := @Subtype.property (List (hpb0.fst.fst.snd × Bool)) (fun l => List.length l ≤ hpb0.fst.snd) hpb0.snd
                                           have q3 := LE.le.trans (Nat.sub_le (List.length hpb0.snd.val) 1) q2
                                           exact Eq.trans_le q1 q3))) : ∀ (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }), List.length (List.tail (delta% ρ.2).val) ≤ (delta% (delta% ρ.1).2)) ρ⟩) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => { l // List.length l ≤ (delta% ρ.2) }) (Path n J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) p) (Path n J) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q12 := @Eq.trans_le ℕ
                                           have q13 := @LE.le.trans ℕ Nat.instPreorder
                                           have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q16 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                             have q6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4
                                             (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q15 := (fun (q7 : Reidx q1)
                                             (q8 : (i : ShelfModel.Sample) → { l : List (q2 (q7.run i) × Bool) // List.length l ≤ q4 (q7.run i) }) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun
                                             (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q8 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                             (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q7)) (@Rep.reidx q1 _ _ n q4 q5 q7)) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun
                                             (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                                             (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q7)) (@Rep.reidx q1 _ _ n q4 q5 q7)) :); have q14 := (Transfer.Prog.fits _ (fun
                                             (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) => { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.1.2 }) (fun ρ =>
                                             ⟨List.tail ρ.2.val, q12 List.length_tail (q13 (Nat.sub_le (List.length ρ.2.val) 1) ρ.2.property)⟩) _ (Path n J) _ q10 q11 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _
                                             (Path n J) _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                           exact Transfer.doneClose _ _ q20)))
def head (p : Path n J) (j : J) : J := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) (fun
  (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) => (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun
  (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) => (delta% (List.headD (delta% (delta% ρ.1).2).val
  ((delta% ρ.2), false)).1)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) (fun
  (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) => (delta% (delta% (delta% ρ.1).1).2)) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun
  (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) (Path n J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) p) j) J (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q19 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                              have q6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4
                                              (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q18 := (fun (q7 : Reidx q1)
                                              (q8 : (i : ShelfModel.Sample) → { l : List (q2 (q7.run i) × Bool) // List.length l ≤ q4 (q7.run i) }) (q9 : Rep q7.stage p q8) => have q16 := (fun (q10 : Reidx q7.stage)
                                              (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage j q11) => have q13 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                                              { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                                              (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q3 q7) q10)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q1 _ _ n q4 q5 q7) q10)) (@Rep.reidx _ _ _ p q8 q9 q10) :);
                                              have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.2) (fun ρ => (List.headD ρ.1.2.val
                                              (ρ.2, false)).1) _ J _ q14 (Rep.reidx (Rep.reidx q3 q7) q10) :); (Transfer.doneBase q10.stage _ q15 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q16 :) :); (Transfer.discharge _ _
                                              (Path n J) _ _ q6 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
                                            exact Transfer.doneClose _ _ q23))
def bit (p : Path n J) : fixed Bool := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) (fun
  (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) => Bool) (fun
  (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) => List.headD (List.map Prod.snd (delta% ρ.2).val) false) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ)
  (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) (Path n J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) p) (fixed Bool) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                              have q6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4
                                              (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q12 := (fun (q7 : Reidx q1)
                                              (q8 : (i : ShelfModel.Sample) → { l : List (q2 (q7.run i) × Bool) // List.length l ≤ q4 (q7.run i) }) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun
                                              (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q8 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                              (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q7)) (@Rep.reidx q1 _ _ n q4 q5 q7)) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ =>
                                              List.headD (List.map Prod.snd ρ.2.val) false) _ (fixed Bool) _ q10 (@Transfer.tr_std q7.stage Type Bool) :); (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.discharge _ _
                                              (Path n J) _ _ q6 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q15 :)
                                            exact Transfer.doneClose _ _ q17))

@[simp] theorem len_nil : len (nil : Path n J) = 0 := by (suffices q0 : ∀ {J : Type} {n : ℕ}, List.length (α := J × Bool) (Subtype.val (p := fun (l : List (J × Bool)) => List.length l ≤ n) (⟨[], nil._proof_1 (Sigma.mk (β := fun
                                                            (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit J) n)⟩ : { l : List (J × Bool) // List.length l ≤ n })) = OfNat.ofNat (nat_lit 0) from
                                                            (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q22 := fun (q6 : ShelfModel.Stage) => have q20 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q6 J q7) => have q18 := (fun (q9 : ShelfModel.Sample → ℕ)
                                                               (q10 : Rep q6 n q9) => have q11 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _
                                                               (@Transfer.Prog.models_push q6 _ _ _ _ n _ q9 (@Transfer.Prog.models_push q6 (PUnit.{1}) _ _ _ J _ q7 (@Transfer.Prog.models_empty q6) q8) q10) :); have q17 := (fun
                                                               (q12 : Reidx q6) (q13 : (i : ShelfModel.Sample) → { l : List (q7 (q12.run i) × Bool) // List.length l ≤ q9 (q12.run i) }) (q14 : Rep q12.stage (I := Path n J) (α := fun
                                                               (i : ShelfModel.Sample) => { l : List (q7 (q12.run i) × Bool) // List.length l ≤ q9 (q12.run i) }) nil q13) => have q15 := (Transfer.Prog.models_push _ (fun
                                                               (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ nil _ q13 (@Transfer.Prog.models_push _ _ _ _ _ n _ _
                                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q6 _ _ J q7 q8 q12)) (@Rep.reidx q6 _ _ n q9 q10 q12)) q14 :);
                                                               have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q15 (@Transfer.tr_std q12.stage Type ℕ) :); (Transfer.doneBase q12.stage _ q16 :) :);
                                                               (Transfer.discharge _ _ (Path n J) _ _ q11 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℕ) q18 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 1) Type) q20 :)
                                                             have q30 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
                                                             have q31 := fun {q29 : ℕ} => eq_true (@zero_le _ _ _ q30 q29)
                                                             have q39 := fun (q23 : ShelfModel.Stage) => have q37 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q23 J q24) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ J _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q35 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q23 n q26) =>
                                                               have q28 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _
                                                               (@Transfer.Prog.models_push q23 _ _ _ _ n _ q26 (@Transfer.Prog.models_push q23 (PUnit.{1}) _ _ _ J _ q24 (@Transfer.Prog.models_empty q23) q25) q27) :);
                                                               have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q26 q32 q27 :); have q34 := (Transfer.Prog.fits _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                                                               { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ => ⟨[], of_eq_true q31⟩) _ (Path n J) _ q33 q28 :); (Transfer.doneBase q23 _ q34 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℕ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q37 :)
                                                             have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q49 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                                               have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1
                                                               (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q41 q5 :);
                                                               have q43 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ nil _ (fun i =>
                                                               ⟨[], of_eq_true q31⟩) q42 q40 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q43 :); have q45 := (Transfer.tr_eq _ _ (len (n := n)
                                                               (J := J) nil) _ _ _ q44 (@Transfer.tr_std q1 ℕ 0) :); have q47 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 q46) (q4 q46) :); (Transfer.doneBase q1 _
                                                               (Transfer.finish _ _ q45 q47) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q49 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :)
                                                             exact Transfer.doneClose _ _ q53); clear n J len_nil; intro J n); rfl

@[simp] theorem zero_iff {p : Path n J} : len p = 0 ↔ p = nil := by (suffices q0 : ∀ {J : Type} {n : ℕ} {p : { l // List.length l ≤ n }}, List.length p.val = 0 ↔ p = ⟨[], nil._proof_1 ⟨⟨PUnit.unit, J⟩, n⟩⟩ from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q26 := fun (q10 : ShelfModel.Stage) => have q24 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q10 J q11) => have q22 := (fun (q13 : ShelfModel.Sample → ℕ)
                                                                          (q14 : Rep q10 n q13) => have q15 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                                                                          { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q10 _ _ _ _ n _ q13 (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ J _ q11
                                                                          (@Transfer.Prog.models_empty q10) q12) q14) :); have q21 := (fun (q16 : Reidx q10)
                                                                          (q17 : (i : ShelfModel.Sample) → { l : List (q11 (q16.run i) × Bool) // List.length l ≤ q13 (q16.run i) }) (q18 : Rep q16.stage p q17) =>
                                                                          have q19 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q17
                                                                          (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q10 _ _ J q11 q12 q16))
                                                                          (@Rep.reidx q10 _ _ n q13 q14 q16)) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q19
                                                                          (@Transfer.tr_std q16.stage Type ℕ) :); (Transfer.doneBase q16.stage _ q20 :) :); (Transfer.discharge _ _ (Path n J) _ _ q15 q21 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q24 :)
                                                                        have q37 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
                                                                        have q38 := fun {q36 : ℕ} => eq_true (@zero_le _ _ _ q37 q36)
                                                                        have q46 := fun (q30 : ShelfModel.Stage) => have q44 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 J q31) => have q39 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Type) (GermKit.U.standard Type) _ J _ q31 (@Transfer.Prog.models_empty q30) q32 :); have q42 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q30 n q33) =>
                                                                          have q35 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _
                                                                          (@Transfer.Prog.models_push q30 _ _ _ _ n _ q33 (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ J _ q31 (@Transfer.Prog.models_empty q30) q32) q34) :);
                                                                          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q33 q39 q34 :); have q41 := (Transfer.Prog.fits _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                                                                          { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ => ⟨[], of_eq_true q38⟩) _ (Path n J) _ q40 q35 :); (Transfer.doneBase q30 _ q41 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q44 :)
                                                                        have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q53 := (fun (q4 : ShelfModel.Sample → ℕ)
                                                                          (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _
                                                                          (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q52 := (fun
                                                                          (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → { l : List (q2 (q7.run i) × Bool) // List.length l ≤ q4 (q7.run i) }) (q9 : Rep q7.stage p q8) =>
                                                                          have q27 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q8
                                                                          (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q7))
                                                                          (@Rep.reidx q1 _ _ n q4 q5 q7)) q9 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q27 :); have q29 := (Transfer.tr_eq _ _
                                                                          (len p) _ _ _ q28 (@Transfer.tr_std q7.stage ℕ 0) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _
                                                                          (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q7))
                                                                          (@Rep.reidx q1 _ _ n q4 q5 q7)) :); have q48 := (Transfer.tr_iff _ _ _ _ q29 (Transfer.tr_eq _ _ _ nil _ _ q9 q47) :); have q50 := (fun (q49 : ShelfModel.Sample) =>
                                                                          @q0 (q2 (q7.run q49)) (q4 (q7.run q49)) (q8 q49) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q48 q50) :) :); (Transfer.discharge _ _
                                                                          (Path n J) _ _ q6 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q53 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q55 :)
                                                                        exact Transfer.doneClose _ _ q57); clear n J zero_iff p; intro J n p); simp [Subtype.ext_iff]

theorem cons_props {p : Path n J} (h : len p < n) (j k : J) (b : fixed Bool) :
    len (cons j b p) = len p+1 ∧ tail (cons j b p) = p ∧
    head (cons j b p) k = j ∧ bit (cons j b p) = b := by
  (suffices q0 : ∀ {x8 : Type}, ∀ {x9 : ℕ}, ∀ {x10 : { l : List (x8 × Bool) // List.length l ≤ x9 }}, (List.length x10.val < x9) → ∀ (x12 : x8), ∀ (x13 : Bool), ∀ (x14 : x8), @And (@Eq ℕ (List.length (if h : List.length x10.val < x9 then
     ⟨(x12, x13) :: x10.val, cons._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x8⟩, x9⟩, x10⟩, x12⟩, x13⟩ h⟩ else x10).val) (@HAdd.hAdd ℕ ℕ ℕ _ (List.length x10.val) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@And (⟨List.tail
     (if h : List.length x10.val < x9 then ⟨(x12, x13) :: x10.val, cons._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x8⟩, x9⟩, x10⟩, x12⟩, x13⟩ h⟩ else x10).val, tail._proof_1 ⟨⟨⟨PUnit.unit, x8⟩, x9⟩, if h : List.length x10.val < x9 then
     ⟨(x12, x13) :: x10.val, cons._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x8⟩, x9⟩, x10⟩, x12⟩, x13⟩ h⟩ else x10⟩⟩ = x10) ((List.headD (if h : List.length x10.val < x9 then ⟨(x12, x13) :: x10.val, cons._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, x8⟩, x9⟩, x10⟩, x12⟩, x13⟩ h⟩ else x10).val (x14, false)).1 = x12 ∧ List.headD (List.map Prod.snd (if h : List.length x10.val < x9 then ⟨(x12, x13) :: x10.val, cons._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, x8⟩, x9⟩, x10⟩, x12⟩, x13⟩ h⟩ else x10).val) false = x13)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
      let q11 := Path n J
      have q28 := fun (q12 : ShelfModel.Stage) => have q26 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 J q13) => have q24 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12 n q15) =>
        have q17 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q12 _ _ _ _ n _ q15 (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ J _ q13 (@Transfer.Prog.models_empty q12) q14) q16) :); have q23 := (fun
        (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → { l : List (q13 (q18.run i) × Bool) // List.length l ≤ q15 (q18.run i) }) (q20 : Rep q18.stage p q19) => have q21 := (Transfer.Prog.models_push _ q6 q11 _ p _ q19
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q12 _ _ J q13 q14 q18)) (@Rep.reidx q12 _ _ n q15 q16 q18)) q20 :);
        have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q21 (@Transfer.tr_std q18.stage Type ℕ) :); (Transfer.doneBase q18.stage _ q22 :) :); (Transfer.discharge _ _ q11 _ _ q17 q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q26 :)
      let q53 := cons j b p
      have q61 := fun (q44 : ShelfModel.Stage) => have q59 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q44 J q45) => have q57 := (fun (q47 : ShelfModel.Sample → ℕ) (q48 : Rep q44 n q47) =>
        have q49 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q44 _ _ _ _ n _ q47 (@Transfer.Prog.models_push q44 (PUnit.{1}) _ _ _ J _ q45 (@Transfer.Prog.models_empty q44) q46) q48) :); have q56 := (fun
        (q50 : Reidx q44) (q51 : (i : ShelfModel.Sample) → { l : List (q45 (q50.run i) × Bool) // List.length l ≤ q47 (q50.run i) }) (q52 : Rep q50.stage q53 q51) => have q54 := (Transfer.Prog.models_push _ q6 q11 _ q53 _ q51
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q44 _ _ J q45 q46 q50)) (@Rep.reidx q44 _ _ n q47 q48 q50)) q52 :);
        have q55 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q54 (@Transfer.tr_std q50.stage Type ℕ) :); (Transfer.doneBase q50.stage _ q55 :) :); (Transfer.discharge _ _ q11 _ _ q49 q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type ℕ) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 1) Type) q59 :)
      let q81 := fun (ρ : Sigma q6) => ρ.1.1.2
      have q95 := fun (q66 : ShelfModel.Stage) => have q93 := (fun (q67 : ShelfModel.Sample → Type) (q68 : Rep q66 J q67) => have q91 := (fun (q69 : ShelfModel.Sample → ℕ) (q70 : Rep q66 n q69) =>
        have q71 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q66 _ _ _ _ n _ q69 (@Transfer.Prog.models_push q66 (PUnit.{1}) _ _ _ J _ q67 (@Transfer.Prog.models_empty q66) q68) q70) :); have q90 := (fun
        (q72 : Reidx q66) (q73 : (i : ShelfModel.Sample) → { l : List (q67 (q72.run i) × Bool) // List.length l ≤ q69 (q72.run i) }) (q74 : Rep q72.stage p q73) => have q88 := (fun (q75 : Reidx q72.stage)
        (q76 : (i : ShelfModel.Sample) → (fun i => q67 (q72.run i)) (q75.run i)) (q77 : Rep q75.stage j q76) => have q80 := (Transfer.Prog.models_push _ q6 q11 _ p _ (fun i => q73 (q75.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q68 q72) q75)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q66 _ _ n q69 q70 q72) q75))
        (@Rep.reidx _ q11 _ p q73 q74 q75) :); have q82 := (Transfer.Prog.models_push _ q81 J _ j _ q76 q80 q77 :); have q84 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q68 q72) q75)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q66 _ _ n q69 q70 q72) q75)) :); have q86 := (fun (q78 : ShelfModel.Sample → Bool)
        (q79 : Rep q75.stage b q78) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q78 q82 q79 :); have q85 := (Transfer.Prog.fits _ (fun (ρ : (_ : Sigma q81) × Bool) =>
        { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun ρ => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨(ρ.1.2, ρ.2) :: ρ.1.1.2.val, cons._proof_1 ρ h⟩ else ρ.1.1.2) _ q11 _ q83 q84 :);
        (Transfer.doneBase q75.stage _ q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75.stage Type Bool) q86 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q68 q72) q88 :) :);
        (Transfer.discharge _ _ q11 _ _ q71 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 Type ℕ) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 (Type 1) Type) q93 :)
      have q120 := fun (q103 : ShelfModel.Stage) => have q118 := (fun (q104 : ShelfModel.Sample → Type) (q105 : Rep q103 J q104) => have q116 := (fun (q106 : ShelfModel.Sample → ℕ) (q107 : Rep q103 n q106) =>
        have q108 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q103 _ _ _ _ n _ q106 (@Transfer.Prog.models_push q103 (PUnit.{1}) _ _ _ J _ q104 (@Transfer.Prog.models_empty q103) q105) q107) :); have q115 := (fun
        (q109 : Reidx q103) (q110 : (i : ShelfModel.Sample) → { l : List (q104 (q109.run i) × Bool) // List.length l ≤ q106 (q109.run i) }) (q111 : Rep q109.stage q53 q110) => have q112 := (Transfer.Prog.models_push _ q6 q11 _ q53 _ q110
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q103 _ _ J q104 q105 q109)) (@Rep.reidx q103 _ _ n q106 q107 q109)) q111 :);
        have q113 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q103 _ _ J q104 q105 q109))
        (@Rep.reidx q103 _ _ n q106 q107 q109)) :); have q114 := (Transfer.Prog.fits _ (fun (ρ : Sigma q6) => { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.1.2 }) (fun ρ => ⟨List.tail ρ.2.val, tail._proof_1 ρ⟩) _ q11 _ q112 q113 :);
        (Transfer.doneBase q109.stage _ q114 :) :); (Transfer.discharge _ _ q11 _ _ q108 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 Type ℕ) q116 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 (Type 1) Type) q118 :)
      have q145 := fun (q123 : ShelfModel.Stage) => have q143 := (fun (q124 : ShelfModel.Sample → Type) (q125 : Rep q123 J q124) => have q141 := (fun (q126 : ShelfModel.Sample → ℕ) (q127 : Rep q123 n q126) =>
        have q128 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q123 _ _ _ _ n _ q126 (@Transfer.Prog.models_push q123 (PUnit.{1}) _ _ _ J _ q124 (@Transfer.Prog.models_empty q123) q125) q127) :); have q140 := (fun
        (q129 : Reidx q123) (q130 : (i : ShelfModel.Sample) → { l : List (q124 (q129.run i) × Bool) // List.length l ≤ q126 (q129.run i) }) (q131 : Rep q129.stage q53 q130) => have q138 := (fun (q132 : Reidx q129.stage)
        (q133 : (i : ShelfModel.Sample) → (fun i => q124 (q129.run i)) (q132.run i)) (q134 : Rep q132.stage k q133) => have q135 := (Transfer.Prog.models_push _ q6 q11 _ q53 _ (fun i => q130 (q132.run i))
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q125 q129) q132)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q123 _ _ n q126 q127 q129) q132)) (@Rep.reidx _ q11 _ q53 q130 q131 q132) :); have q136 := (Transfer.Prog.models_push _ q81 J _ k _ q133 q135 q134 :); have q137 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.2) (fun ρ =>
        (List.headD ρ.1.2.val (ρ.2, false)).1) _ J _ q136 (Rep.reidx (Rep.reidx q125 q129) q132) :); (Transfer.doneBase q132.stage _ q137 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q125 q129) q138 :) :);
        (Transfer.discharge _ _ q11 _ _ q128 q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123 Type ℕ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123 (Type 1) Type) q143 :)
      have q164 := fun (q148 : ShelfModel.Stage) => have q162 := (fun (q149 : ShelfModel.Sample → Type) (q150 : Rep q148 J q149) => have q160 := (fun (q151 : ShelfModel.Sample → ℕ) (q152 : Rep q148 n q151) =>
        have q153 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q148 _ _ _ _ n _ q151 (@Transfer.Prog.models_push q148 (PUnit.{1}) _ _ _ J _ q149 (@Transfer.Prog.models_empty q148) q150) q152) :); have q159 := (fun
        (q154 : Reidx q148) (q155 : (i : ShelfModel.Sample) → { l : List (q149 (q154.run i) × Bool) // List.length l ≤ q151 (q154.run i) }) (q156 : Rep q154.stage q53 q155) => have q157 := (Transfer.Prog.models_push _ q6 q11 _ q53 _ q155
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q148 _ _ J q149 q150 q154)) (@Rep.reidx q148 _ _ n q151 q152 q154)) q156 :);
        have q158 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => List.headD (List.map Prod.snd ρ.2.val) false) _ (fixed Bool) _ q157 (@Transfer.tr_std q154.stage Type Bool) :); (Transfer.doneBase q154.stage _ q158 :) :);
        (Transfer.discharge _ _ q11 _ _ q153 q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q148 Type ℕ) q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q148 (Type 1) Type) q162 :)
      have q185 := fun (q1 : ShelfModel.Stage) => have q183 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q181 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.rep_readType _ q6 _ _
        (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q180 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → { l : List (q2 (q8.run i) × Bool) // List.length l ≤ q4 (q8.run i) }) (q10 : Rep q8.stage p q9) => have q29 := (Transfer.Prog.models_push _ q6 q11 _ p _ q9 (@Transfer.Prog.models_push _ _ _ _ _ n _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ J q2 q3 q8)) (@Rep.reidx q1 _ _ n q4 q5 q8)) q10 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q28) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len p) _ (fun i => List.length (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) q31 (Rep.reidx q5 q8) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q32 :); have q179 := (fun
        (q34 : Reidx q8.stage) (q35 : ∀ (i : ShelfModel.Sample), List.length (q9 (q34.run i)).val < q4 (q8.run (q34.run i))) => have q177 := (fun (q36 : Reidx q34.stage) (q37 : (i : ShelfModel.Sample) → q2 (q8.run (q34.run (q36.run i))))
        (q38 : Rep q36.stage j q37) => have q175 := (fun (q39 : ShelfModel.Sample → Bool) (q40 : Rep q36.stage b q39) => have q173 := (fun (q41 : Reidx q36.stage) (q42 : (i : ShelfModel.Sample) → q2 (q8.run (q34.run (q36.run (q41.run i)))))
        (q43 : Rep q41.stage k q42) => have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q8) q34) q36) q41 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q34) q36) q41 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q8.run (q34.run (q36.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q63 :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run (q34.run (q36.run (q41.run i))))) q64 q62 :); have q96 := (Transfer.Prog.models_push _ q6 q11 _ p _ (fun i => q9 (q34.run (q36.run (q41.run i)))) q65 (@Rep.reidx _ q11 _ p _
        (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p q9 q10 q34) q36) q41) :); have q97 := (Transfer.Prog.models_push _ q81 J _ j _ (fun i => q37 (q41.run i)) q96 (Rep.reidx q38 q41) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        Bool) (fixed Bool) _ b _ (fun i => q39 (q41.run i)) q97 (Rep.reidx q40 q41) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q95) _ q98 :); have q100 := (@Transfer.Prog.models_push q41.stage
        ((_ : (_ : PUnit.{1}) × Type) × ℕ) q6 q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) q53 (fun i =>
        ⟨⟨PUnit.unit, q2 (q8.run (q34.run (q36.run (q41.run i))))⟩, q4 (q8.run (q34.run (q36.run (q41.run i))))⟩) (fun i => if h : List.length (q9 (q34.run (q36.run (q41.run i)))).val < q4 (q8.run (q34.run (q36.run (q41.run i)))) then ⟨(q37
        (q41.run i), q39 (q41.run i)) :: (q9 (q34.run (q36.run (q41.run i)))).val, cons._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q34.run (q36.run (q41.run i))))⟩, q4 (q8.run (q34.run (q36.run (q41.run i))))⟩, q9 (q34.run (q36.run
        (q41.run i)))⟩, q37 (q41.run i)⟩, q39 (q41.run i)⟩ h⟩ else q9 (q34.run (q36.run (q41.run i)))) q65 q99 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ q100 :);
        have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (len p) 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q41.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q96)) (@Transfer.tr_std _ ℕ _)) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q120) _ q100 :); have q122 := (Transfer.tr_eq _ _
        (tail q53) _ _ _ q121 (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p q9 q10 q34) q36) q41) :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q145) _
        (@Transfer.Prog.models_push _ _ q81 J _ k _ q42 q100 q43) :); have q147 := (Transfer.tr_eq _ _ (head q53 k) _ _ _ q146 (Rep.reidx q38 q41) :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q164) _ q100 :);
        have q166 := (Transfer.tr_eq _ _ (bit q53) _ _ _ q165 (Rep.reidx q40 q41) :); have q167 := (Transfer.tr_and _ _ _ _ q122 (Transfer.tr_and _ _ _ _ q147 q166) :); have q168 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _
        (len q53) _ _ _ q101 q102) q167 :); have q171 := (fun (q169 : ShelfModel.Sample) => q0 (q35 (q36.run (q41.run q169))) (q37 (q41.run q169)) (q39 (q41.run q169)) (q42 q169) :); (Transfer.doneBase q41.stage _
        (Transfer.finish _ _ q168 q171) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q34) q36) q173 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage Type Bool) q175 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q34) q177 :) :); (Transfer.dischargeProof _ _ _ h _ q33 q179 :) :); (Transfer.discharge _ _ q11 _ _ q7 q180 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q181 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q183 :)
      exact Transfer.doneClose _ _ q185); clear n J cons_props p h j k b; intro J n p h j b k); simp [h,List.headD]

set_option maxHeartbeats 4000000 in
theorem cases_path (p : Path n J) :
    p = nil ∨ ∃ (q : Path n J) (j : J) (b : fixed Bool), len q < n ∧ p = cons j b q := by
  revert p; (suffices q0 : ∀ {J : Type} {n : ℕ} (p : { l // List.length l ≤ n }), p = ⟨[], nil._proof_1 ⟨⟨PUnit.unit, J⟩, n⟩⟩ ∨ ∃ q j b, List.length q.val < n ∧ p = if h : List.length q.val < n then ⟨(j, b) :: q.val, cons._proof_1
               ⟨⟨⟨⟨⟨PUnit.unit, J⟩, n⟩, q⟩, j⟩, b⟩ h⟩ else q from (by
                set_option backward.isDefEq.respectTransparency false in
                let q8 := Path n J
                have q19 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
                have q20 := fun {q18 : ℕ} => eq_true (@zero_le _ _ _ q19 q18)
                have q28 := fun (q12 : ShelfModel.Stage) => have q26 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 J q13) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q13
                  (@Transfer.Prog.models_empty q12) q14 :); have q24 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12 n q15) => have q17 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                  { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q12 _ _ _ _ n _ q15 (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ J _ q13 (@Transfer.Prog.models_empty q12) q14) q16) :);
                  have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q15 q21 q16 :); have q23 := (Transfer.Prog.fits _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 })
                  (fun ρ => ⟨[], of_eq_true q20⟩) _ q8 _ q22 q17 :); (Transfer.doneBase q12 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q24 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q26 :)
                have q95 := fun {q87 : ℕ} {q88 : ℕ} [q89 : Preorder ℕ] [q90 : Add ℕ] [q91 : One ℕ] [q92 : SuccAddOrder ℕ] [q93 : @NoMaxOrder ℕ q89.toLT] => propext (@Order.add_one_le_iff _ q87 q88 _ _ _ _ q93)
                have q125 := fun (q1 : ShelfModel.Stage) => have q123 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q121 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                  have q6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1
                  (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q116 := (fun (q7 : NSA.Obj.El q8) (q9 : Reidx q1)
                  (q10 : (i : ShelfModel.Sample) → { l : List (q2 (q9.run i) × Bool) // List.length l ≤ q4 (q9.run i) }) (q11 : Rep q9.stage q7 q10) => have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _
                  (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q9)) (@Rep.reidx q1 _ _ n q4 q5 q9)) :);
                  have q30 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                  (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q9)) (@Rep.reidx q1 _ _ n q4 q5 q9)) :); have q113 := (fun (q31 : NSA.Obj.El q8) (q32 : Reidx q9.stage)
                  (q33 : (i : ShelfModel.Sample) → { l : List (q2 (q9.run (q32.run i)) × Bool) // List.length l ≤ q4 (q9.run (q32.run i)) }) (q34 : Rep q32.stage q31 q33) => have q59 := (fun (q43 : ShelfModel.Stage) => have q57 := (fun
                  (q44 : ShelfModel.Sample → Type) (q45 : Rep q43 J q44) => have q55 := (fun (q46 : ShelfModel.Sample → ℕ) (q47 : Rep q43 n q46) => have q48 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                  { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q43 _ _ _ _ n _ q46 (@Transfer.Prog.models_push q43 (PUnit.{1}) _ _ _ J _ q44 (@Transfer.Prog.models_empty q43) q45) q47) :);
                  have q54 := (fun (q49 : Reidx q43) (q50 : (i : ShelfModel.Sample) → { l : List (q44 (q49.run i) × Bool) // List.length l ≤ q46 (q49.run i) }) (q51 : Rep q49.stage q31 q50) => have q52 := (Transfer.Prog.models_push _ (fun
                  (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) q8 _ q31 _ q50 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                  (@Transfer.Prog.models_empty _) (@Rep.reidx q43 _ _ J q44 q45 q49)) (@Rep.reidx q43 _ _ n q46 q47 q49)) q51 :); have q53 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q52
                  (@Transfer.tr_std q49.stage Type ℕ) :); (Transfer.doneBase q49.stage _ q53 :) :); (Transfer.discharge _ _ q8 _ _ q48 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type ℕ) q55 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 1) Type) q57 :) :); have q111 := (fun (q35 : NSA.Obj.El J) (q36 : Reidx q32.stage) (q37 : (i : ShelfModel.Sample) → q2 (q9.run (q32.run (q36.run i))))
                  (q38 : Rep q36.stage q35 q37) => have q109 := (fun (q39 : NSA.Obj.El (fixed Bool)) (q40 : Reidx q36.stage) (q41 : ShelfModel.Sample → Bool) (q42 : Rep q40.stage q39 q41) => have q60 := (Rep.reidx (Rep.reidx (Rep.reidx
                  (Rep.reidx q5 q9) q32) q36) q40 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q32) q36) q40 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2
                  (q9.run (q32.run (q36.run (q40.run i))))) (@Transfer.Prog.models_empty q40.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q32.run (q36.run
                  (q40.run i))))) q62 q60 :); have q64 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) q8 _ q31 _ (fun i => q33 (q36.run (q40.run i))) q63
                  (@Rep.reidx _ q8 _ q31 _ (@Rep.reidx _ q8 _ q31 q33 q34 q36) q40) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                  (len q31) _ (fun i => List.length (q33 (q36.run (q40.run i))).val) (@Transfer.Prog.models_empty q40.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q32.run
                  (q36.run (q40.run i))))) q66 q60 :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q67 :); have q106 := (fun (q69 : ShelfModel.Stage) => have q104 := (fun (q70 : ShelfModel.Sample → Type)
                  (q71 : Rep q69 J q70) => have q102 := (fun (q72 : ShelfModel.Sample → ℕ) (q73 : Rep q69 n q72) => have q74 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                  { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q69 _ _ _ _ n _ q72 (@Transfer.Prog.models_push q69 (PUnit.{1}) _ _ _ J _ q70 (@Transfer.Prog.models_empty q69) q71) q73) :);
                  have q101 := (fun (q75 : Reidx q69) (q76 : (i : ShelfModel.Sample) → { l : List (q70 (q75.run i) × Bool) // List.length l ≤ q72 (q75.run i) }) (q77 : Rep q75.stage q31 q76) => have q99 := (fun (q78 : Reidx q75.stage)
                  (q79 : (i : ShelfModel.Sample) → q70 (q75.run (q78.run i))) (q80 : Rep q78.stage q35 q79) => have q83 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                  { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) q8 _ q31 _ (fun i => q76 (q78.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
                  (@Rep.reidx _ _ _ J _ (Rep.reidx q71 q75) q78)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q69 _ _ n q72 q73 q75) q78)) (@Rep.reidx _ q8 _ q31 q76 q77 q78) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                  ρ.1.1.2) J _ q35 _ q79 q83 q80 :); have q86 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _
                  (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q71 q75) q78)) (@Rep.reidx _ _ _ n _
                  (@Rep.reidx q69 _ _ n q72 q73 q75) q78)) :); have q97 := (fun (q81 : ShelfModel.Sample → Bool) (q82 : Rep q78.stage q39 q81) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ q39 _ q81 q84 q82 :);
                  have q96 := (Transfer.Prog.fits _ (fun (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) × Bool) =>
                  { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun ρ => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨(ρ.1.2, ρ.2) :: ρ.1.1.2.val, Eq.mpr (id q95) h⟩ else ρ.1.1.2) _ q8 _ q85 q86 :);
                  (Transfer.doneBase q78.stage _ q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78.stage Type Bool) q97 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q71 q75) q99 :) :);
                  (Transfer.discharge _ _ q8 _ _ q74 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 Type ℕ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 (Type 1) Type) q104 :) :);
                  have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ (@Transfer.Prog.models_push _ _ _ _ _ q39 _ q41 (@Transfer.Prog.models_push _ _ _ J _ q35 _ _ q64 (@Rep.reidx _ J _ q35 q37 q38 q40)) q42) :);
                  have q108 := (Transfer.tr_eq _ _ _ (cons q35 q39 q31) _ _ (@Rep.reidx _ q8 _ q7 _ (@Rep.reidx _ q8 _ q7 _ (@Rep.reidx _ q8 _ q7 q10 q11 q32) q36) q40) q107 :); (Transfer.tr_and _ _ _ _ q68 q108 :) :); (Transfer.tr_ex _ _
                  (fun b => len q31 < n ∧ q7 = cons q35 b q31) (fun i b => List.length (q33 (q36.run i)).val < q4 (q9.run (q32.run (q36.run i))) ∧ q10 (q32.run (q36.run i)) = if h : List.length (q33 (q36.run i)).val < q4 (q9.run (q32.run
                  (q36.run i))) then ⟨(q37 i, b) :: (q33 (q36.run i)).val, Eq.mpr (id q95) h⟩ else q33 (q36.run i)) (@Transfer.tr_std q36.stage Type Bool) q109 :) :); (Transfer.tr_ex _ _ (fun j => ∃ b, len q31 < n ∧ q7 = cons j b q31)
                  (fun i j => ∃ b, List.length (q33 i).val < q4 (q9.run (q32.run i)) ∧ q10 (q32.run i) = if h : List.length (q33 i).val < q4 (q9.run (q32.run i)) then ⟨(j, b) :: (q33 i).val, Eq.mpr (id q95) h⟩ else q33 i) (Rep.reidx
                  (Rep.reidx q3 q9) q32) q111 :) :); have q114 := (@Transfer.tr_ex q9.stage q8 (fun (i : ShelfModel.Sample) => { l : List (q2 (q9.run i) × Bool) // List.length l ≤ q4 (q9.run i) }) (fun q =>
                  ∃ j b, len q < n ∧ q7 = cons j b q) (fun i q => ∃ j b, List.length q.val < q4 (q9.run i) ∧ q10 i = if h : List.length q.val < q4 (q9.run i) then ⟨(j, b) :: q.val, Eq.mpr (id q95) h⟩ else q) q30 q113 :);
                  (Transfer.tr_or _ _ _ _ (Transfer.tr_eq _ _ _ nil _ _ q11 q29) q114 :) :); have q117 := (Transfer.tr_all q8 _ (fun p => p = nil ∨ ∃ q j b, len q < n ∧ p = cons j b q) (fun i p =>
                  p = ⟨[], of_eq_true q20⟩ ∨ ∃ q j b, List.length q.val < q4 i ∧ p = if h : List.length q.val < q4 i then ⟨(j, b) :: q.val, Eq.mpr (id q95) h⟩ else q) q6 q116 :); have q119 := (fun (q118 : ShelfModel.Sample) => @q0 (q2 q118)
                  (q4 q118) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q117 q119) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q121 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q123 :)
                exact Transfer.doneClose _ _ q125); clear n J cases_path; intro J n)
  rintro ⟨_|⟨⟨j,b⟩,t⟩,h⟩
  · exact Or.inl rfl
  try dsimp only at h
  simp only [List.length_cons] at h
  exact Or.inr ⟨⟨t,by (try dsimp only); omega⟩,j,b,h,(dif_pos h).symm⟩

theorem len_cons {p : Path n J} (h : len p < n) (j : J) (b : fixed Bool) :
    len (cons j b p) = len p+1 := (cons_props h j j b).1

theorem len_snoc {p : Path n J} (h : len p < n) (j : J) (b : fixed Bool) :
    len (snoc p j b) = len p+1 := by (suffices q0 : ∀ {x7 : Type}, ∀ {x8 : ℕ}, ∀ {x9 : { l : List (x7 × Bool) // List.length l ≤ x8 }}, (List.length x9.val < x8) → ∀ (x11 : x7), ∀ (x12 : Bool), @Eq ℕ (List.length
                                        (if h : List.length x9.val < x8 then ⟨x9.val ++ [(x11, x12)], snoc._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x7⟩, x8⟩, x9⟩, x11⟩, x12⟩ h⟩ else x9).val) (@HAdd.hAdd ℕ ℕ ℕ _ (List.length x9.val) (@OfNat.ofNat ℕ
                                        (nat_lit 1) One.toOfNat1)) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q6 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
                                         let q11 := Path n J
                                         have q28 := fun (q12 : ShelfModel.Stage) => have q26 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 J q13) => have q24 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12 n q15) =>
                                           have q17 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q12 _ _ _ _ n _ q15 (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ J _ q13
                                           (@Transfer.Prog.models_empty q12) q14) q16) :); have q23 := (fun (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → { l : List (q13 (q18.run i) × Bool) // List.length l ≤ q15 (q18.run i) })
                                           (q20 : Rep q18.stage p q19) => have q21 := (Transfer.Prog.models_push _ q6 q11 _ p _ q19 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                                           (@Transfer.Prog.models_empty _) (@Rep.reidx q12 _ _ J q13 q14 q18)) (@Rep.reidx q12 _ _ n q15 q16 q18)) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _
                                           (fixed ℕ) _ q21 (@Transfer.tr_std q18.stage Type ℕ) :); (Transfer.doneBase q18.stage _ q22 :) :); (Transfer.discharge _ _ q11 _ _ q17 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q12 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q26 :)
                                         have q57 := fun (q41 : ShelfModel.Stage) => have q55 := (fun (q42 : ShelfModel.Sample → Type) (q43 : Rep q41 J q42) => have q53 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q41 n q44) =>
                                           have q46 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q41 _ _ _ _ n _ q44 (@Transfer.Prog.models_push q41 (PUnit.{1}) _ _ _ J _ q42
                                           (@Transfer.Prog.models_empty q41) q43) q45) :); have q52 := (fun (q47 : Reidx q41) (q48 : (i : ShelfModel.Sample) → { l : List (q42 (q47.run i) × Bool) // List.length l ≤ q44 (q47.run i) })
                                           (q49 : Rep q47.stage (snoc p j b) q48) => have q50 := (Transfer.Prog.models_push _ q6 q11 _ (snoc p j b) _ q48 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                           (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q41 _ _ J q42 q43 q47)) (@Rep.reidx q41 _ _ n q44 q45 q47)) q49 :); have q51 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
                                           List.length ρ.2.val) _ (fixed ℕ) _ q50 (@Transfer.tr_std q47.stage Type ℕ) :); (Transfer.doneBase q47.stage _ q51 :) :); (Transfer.discharge _ _ q11 _ _ q46 q52 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℕ) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 1) Type) q55 :)
                                         let q73 := fun (ρ : Sigma q6) => ρ.1.1.2
                                         have q87 := fun (q58 : ShelfModel.Stage) => have q85 := (fun (q59 : ShelfModel.Sample → Type) (q60 : Rep q58 J q59) => have q83 := (fun (q61 : ShelfModel.Sample → ℕ) (q62 : Rep q58 n q61) =>
                                           have q63 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q58 _ _ _ _ n _ q61 (@Transfer.Prog.models_push q58 (PUnit.{1}) _ _ _ J _ q59
                                           (@Transfer.Prog.models_empty q58) q60) q62) :); have q82 := (fun (q64 : Reidx q58) (q65 : (i : ShelfModel.Sample) → { l : List (q59 (q64.run i) × Bool) // List.length l ≤ q61 (q64.run i) })
                                           (q66 : Rep q64.stage p q65) => have q80 := (fun (q67 : Reidx q64.stage) (q68 : (i : ShelfModel.Sample) → (fun i => q59 (q64.run i)) (q67.run i)) (q69 : Rep q67.stage j q68) =>
                                           have q72 := (Transfer.Prog.models_push _ q6 q11 _ p _ (fun i => q65 (q67.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                                           (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q60 q64) q67)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q58 _ _ n q61 q62 q64) q67)) (@Rep.reidx _ q11 _ p q65 q66 q67) :);
                                           have q74 := (Transfer.Prog.models_push _ q73 J _ j _ q68 q72 q69 :); have q76 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                           (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q60 q64) q67)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q58 _ _ n q61 q62 q64) q67)) :); have q78 := (fun
                                           (q70 : ShelfModel.Sample → Bool) (q71 : Rep q67.stage b q70) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q70 q74 q71 :); have q77 := (Transfer.Prog.fits _ (fun
                                           (ρ : (_ : Sigma q73) × Bool) => { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun ρ => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then
                                           ⟨ρ.1.1.2.val ++ [(ρ.1.2, ρ.2)], snoc._proof_1 ρ h⟩ else ρ.1.1.2) _ q11 _ q75 q76 :); (Transfer.doneBase q67.stage _ q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q67.stage Type Bool) q78 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q60 q64) q80 :) :); (Transfer.discharge _ _ q11 _ _ q63 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q58 Type ℕ) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type 1) Type) q85 :)
                                         have q119 := fun (q1 : ShelfModel.Stage) => have q117 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q115 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                           have q7 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :);
                                           have q114 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → { l : List (q2 (q8.run i) × Bool) // List.length l ≤ q4 (q8.run i) }) (q10 : Rep q8.stage p q9) =>
                                           have q29 := (Transfer.Prog.models_push _ q6 q11 _ p _ q9 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q8.stage)
                                           (@Rep.reidx q1 _ _ J q2 q3 q8)) (@Rep.reidx q1 _ _ n q4 q5 q8)) q10 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :); have q31 := (Transfer.Prog.models_push _
                                           (fun ρ => ℕ) (fixed ℕ) _ (len p) _ (fun i => List.length (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
                                           q4 (q8.run i)) q31 (Rep.reidx q5 q8) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q32 :); have q113 := (fun (q34 : Reidx q8.stage)
                                           (q35 : ∀ (i : ShelfModel.Sample), List.length (q9 (q34.run i)).val < q4 (q8.run (q34.run i))) => have q111 := (fun (q36 : Reidx q34.stage) (q37 : (i : ShelfModel.Sample) → q2 (q8.run (q34.run
                                           (q36.run i)))) (q38 : Rep q36.stage j q37) => have q88 := (Transfer.Prog.models_push _ q6 q11 _ p _ (fun i => q9 (q34.run (q36.run i))) (@Transfer.Prog.models_push _ _ _ _ _ n _ _
                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx q3 q8) q34) q36)) (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _
                                           (Rep.reidx q5 q8) q34) q36)) (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p q9 q10 q34) q36) :); have q89 := (Transfer.Prog.models_push _ q73 J _ j _ q37 q88 q38 :);
                                           have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q8.run (q34.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx
                                           (Rep.reidx q3 q8) q34) q36) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run (q34.run (q36.run i)))) q100 (Rep.reidx (Rep.reidx
                                           (Rep.reidx q5 q8) q34) q36) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (len p) 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q88)) (@Transfer.tr_std _ ℕ _)) :);
                                           have q109 := (fun (q39 : ShelfModel.Sample → Bool) (q40 : Rep q36.stage b q39) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q39 q89 q40 :);
                                           have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ q90 :); have q99 := (fun (q92 : ShelfModel.Sample) (q93 : List.length (q9 (q34.run (q36.run q92))).val < q4 (q8.run
                                           (q34.run (q36.run q92)))) => have q94 := (@List.length_append (Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst
                                           (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ)
                                           (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) × Bool)
                                           (Subtype.val (p := fun (l : List (Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q73) (Sigma.fst
                                           (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun
                                           (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) × Bool)) =>
                                           List.length l ≤ Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun
                                           (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run
                                           (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) (Sigma.snd (β := q6) (Sigma.fst (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) =>
                                           Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                           Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) ([(Sigma.snd (β := q73) (Sigma.fst (β := fun
                                           (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun
                                           (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92))), Sigma.snd (β := fun
                                           (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun
                                           (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))]) :);
                                           have q95 := (@congrArg _ ℕ _ _ (HAdd.hAdd (List.length (α := Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst
                                           (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ)
                                           (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) × Bool)
                                           (Subtype.val (p := fun (l : List (Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q73) (Sigma.fst
                                           (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun
                                           (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) × Bool)) =>
                                           List.length l ≤ Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun
                                           (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run
                                           (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) (Sigma.snd (β := q6) (Sigma.fst (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) =>
                                           Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                           Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92))))))))
                                           (@zero_add ℕ Nat.instAddMonoid.toAddZeroClass 1) :); have q96 := (@congrArg _ (ℕ → Prop) _ _ LE.le (Eq.trans q94 q95) :); have q97 := (congrFun' q96 (Sigma.snd (β := fun
                                           (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73)
                                           (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run
                                           (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) :); have q98 := (@Order.add_one_le_iff _ (List.length (α := Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst
                                           (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk
                                           (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run
                                           (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) × Bool) (Subtype.val (p := fun (l : List (Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun
                                           (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73)
                                           (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run
                                           (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) × Bool)) => List.length l ≤ Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst
                                           (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ)
                                           (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92))))))
                                           (Sigma.snd (β := q6) (Sigma.fst (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun
                                           (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run
                                           (q36.run q92)))) (q37 q92)) (q39 q92))))))) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q73) (Sigma.fst (β := fun (ρ : Sigma q73) => Bool)
                                           (Sigma.mk (β := fun (ρ : Sigma q73) => Bool) (Sigma.mk (β := q73) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit
                                           (q2 (q8.run (q34.run (q36.run q92))))) (q4 (q8.run (q34.run (q36.run q92))))) (q9 (q34.run (q36.run q92)))) (q37 q92)) (q39 q92)))))) _ _ _ _ Nat.instNoMaxOrder :); (Eq.mpr (id (Eq.trans q97
                                           (propext q98))) q93 :) :); have q102 := (@Transfer.Prog.models_push q36.stage ((_ : (_ : PUnit.{1}) × Type) × ℕ) q6 q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) (snoc p j b) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q34.run (q36.run i)))⟩, q4 (q8.run (q34.run
                                           (q36.run i)))⟩) (fun i => if h : List.length (q9 (q34.run (q36.run i))).val < q4 (q8.run (q34.run (q36.run i))) then ⟨(q9 (q34.run (q36.run i))).val ++ [(q37 i, q39 i)], q99 i h⟩ else q9 (q34.run
                                           (q36.run i))) q101 q91 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q102 :); have q105 := (Transfer.tr_eq _ _ (len (snoc p j b)) _ _ _ q103 q104 :);
                                           have q107 := (fun (q106 : ShelfModel.Sample) => q0 (q35 (q36.run q106)) (q37 q106) (q39 q106) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q105 q107) :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage Type Bool) q109 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q34) q111 :) :);
                                           (Transfer.dischargeProof _ _ _ h _ q33 q113 :) :); (Transfer.discharge _ _ q11 _ _ q7 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q115 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q117 :)
                                         exact Transfer.doneClose _ _ q119); clear n J len_snoc p h j b; intro J n p h j b); simp [h]

@[simp] theorem snoc_nil (j : J) (b : fixed Bool) : snoc (nil : Path n J) j b = cons j b nil :=
  by (suffices q0 : ∀ {J : Type} {n : ℕ} (j : J) (b : Bool), Eq (α := { l : List (J × Bool) // List.length l ≤ n }) (if h : List.length (α := J × Bool) (Subtype.val (p := fun (l : List (J × Bool)) => List.length l ≤ n) (⟨[], nil._proof_1
        (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit J) n)⟩ : { l : List (J × Bool) // List.length l ≤ n })) < n then ⟨Subtype.val (p := fun (l : List (J × Bool)) =>
        List.length l ≤ n) ⟨[], nil._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit J) n)⟩ ++ [(j, b)], snoc._proof_1 (Sigma.mk (β := fun
        (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) => Bool) (Sigma.mk (β := fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) => ρ.1.1.2) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 })
        (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit J) n) ⟨[], nil._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        Type) PUnit.unit J) n)⟩) j) b) h⟩ else ⟨[], nil._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit J) n)⟩) (if h : List.length (α := J × Bool) (Subtype.val
        (p := fun (l : List (J × Bool)) => List.length l ≤ n) (⟨[], nil._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        Type) PUnit.unit J) n)⟩ : { l : List (J × Bool) // List.length l ≤ n })) < n then ⟨(j, b) :: Subtype.val (p := fun (l : List (J × Bool)) => List.length l ≤ n) ⟨[], nil._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ)
        (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit J) n)⟩, cons._proof_1 (Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) => Bool) (Sigma.mk
        (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) => ρ.1.1.2) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
        { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit J) n) ⟨[], nil._proof_1 (Sigma.mk (β := fun
        (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit J) n)⟩) j) b) h⟩ else ⟨[], nil._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        Type) PUnit.unit J) n)⟩) from (by
         set_option backward.isDefEq.respectTransparency false in
         let q20 := Path n J
         have q30 := @Eq.trans Prop
         have q31 := @congrFun' ℕ Prop
         have q32 := @congrArg ℕ (ℕ → Prop)
         have q33 := @Eq.trans ℕ
         have q34 := @congrArg ℕ ℕ
         have q35 := @zero_add ℕ Nat.instAddMonoid.toAddZeroClass 1
         have q44 := fun {q36 : ℕ} {q37 : ℕ} [q38 : Preorder ℕ] [q39 : Add ℕ] [q40 : One ℕ] [q41 : SuccAddOrder ℕ] [q42 : @NoMaxOrder ℕ q38.toLT] => propext (@Order.add_one_le_iff _ q36 q37 _ _ _ _ q42)
         have q55 := fun (q11 : ShelfModel.Stage) => have q53 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 J q12) => have q51 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11 n q14) =>
           have q16 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q11 _ _ _ _ n _ q14 (@Transfer.Prog.models_push q11
           (PUnit.{1}) _ _ _ J _ q12 (@Transfer.Prog.models_empty q11) q13) q15) :); have q50 := (fun (q17 : Reidx q11) (q18 : (i : ShelfModel.Sample) → { l : List (q12 (q17.run i) × Bool) // List.length l ≤ q14 (q17.run i) })
           (q19 : Rep q17.stage (I := q20) (α := fun (i : ShelfModel.Sample) => { l : List (q12 (q17.run i) × Bool) // List.length l ≤ q14 (q17.run i) }) nil q18) => have q48 := (fun (q21 : Reidx q17.stage)
           (q22 : (i : ShelfModel.Sample) → q12 (q17.run (q21.run i))) (q23 : Rep q21.stage j q22) => have q26 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
           { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) q20 _ nil _ (fun i => q18 (q21.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
           (@Rep.reidx _ _ _ J _ (Rep.reidx q13 q17) q21)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q11 _ _ n q14 q15 q17) q21)) (@Rep.reidx _ q20 _ _ q18 q19 q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
           ρ.1.1.2) J _ j _ q22 q26 q23 :); have q29 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q13 q17) q21)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q11 _ _ n q14 q15 q17) q21)) :); have q46 := (fun
           (q24 : ShelfModel.Sample → Bool) (q25 : Rep q21.stage b q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q24 q27 q25 :); have q45 := (Transfer.Prog.fits _ (fun
           (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) × Bool) => { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun
           (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) × Bool) => if h : List.length (α := ρ.1.1.1.1.2 × Bool) (Subtype.val (p := fun (l : List
           (ρ.1.1.1.1.2 × Bool)) => List.length l ≤ ρ.1.1.1.2) ρ.1.1.2) < ρ.1.1.1.2 then ⟨HAppend.hAppend (α := List (ρ.1.1.1.1.2 × Bool)) (Subtype.val (p := fun (l : List (ρ.1.1.1.1.2 × Bool)) =>
           List.length l ≤ ρ.1.1.1.2) ρ.1.1.2) [(ρ.1.2, ρ.2)], Eq.mpr (id (q30 (b := List.length (α := ρ.1.1.1.1.2 × Bool) (Subtype.val (p := fun (l : List (ρ.1.1.1.1.2 × Bool)) => List.length l ≤ ρ.1.1.1.2) ρ.1.1.2) + OfNat.ofNat
           (nat_lit 1) ≤ ρ.1.1.1.2) (q31 (f := LE.le (List.length (HAppend.hAppend (α := List (ρ.1.1.1.1.2 × Bool)) (Subtype.val (p := fun (l : List (ρ.1.1.1.1.2 × Bool)) => List.length l ≤ ρ.1.1.1.2) ρ.1.1.2) [(ρ.1.2, ρ.2)]))) (g := LE.le
           (List.length (α := ρ.1.1.1.1.2 × Bool) (Subtype.val (p := fun (l : List (ρ.1.1.1.1.2 × Bool)) => List.length l ≤ ρ.1.1.1.2) ρ.1.1.2) + OfNat.ofNat (nat_lit 1))) (q32 LE.le (q33 List.length_append (q34 (HAdd.hAdd (List.length
           (α := ρ.1.1.1.1.2 × Bool) (Subtype.val (p := fun (l : List (ρ.1.1.1.1.2 × Bool)) => List.length l ≤ ρ.1.1.1.2) ρ.1.1.2))) q35))) ρ.1.1.1.2) q44)) h⟩ else ρ.1.1.2) _ q20 _ q28 q29 :); (Transfer.doneBase q21.stage _ q45 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type Bool) q46 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q13 q17) q48 :) :); (Transfer.discharge _ _ q20 _ _ q16 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
           (@Transfer.tr_std q11 Type ℕ) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q53 :)
         have q63 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
         have q64 := fun {q62 : ℕ} => eq_true (@zero_le _ _ _ q63 q62)
         have q72 := fun (q56 : ShelfModel.Stage) => have q70 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q56 J q57) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q57
           (@Transfer.Prog.models_empty q56) q58 :); have q68 := (fun (q59 : ShelfModel.Sample → ℕ) (q60 : Rep q56 n q59) => have q61 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
           { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q56 _ _ _ _ n _ q59 (@Transfer.Prog.models_push q56 (PUnit.{1}) _ _ _ J _ q57 (@Transfer.Prog.models_empty q56) q58) q60) :);
           have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q59 q65 q60 :); have q67 := (Transfer.Prog.fits _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ =>
           ⟨[], of_eq_true q64⟩) _ q20 _ q66 q61 :); (Transfer.doneBase q56 _ q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type ℕ) q68 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) Type) q70 :)
         have q106 := fun (q78 : ShelfModel.Stage) => have q104 := (fun (q79 : ShelfModel.Sample → Type) (q80 : Rep q78 J q79) => have q102 := (fun (q81 : ShelfModel.Sample → ℕ) (q82 : Rep q78 n q81) =>
           have q83 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q78 _ _ _ _ n _ q81 (@Transfer.Prog.models_push q78
           (PUnit.{1}) _ _ _ J _ q79 (@Transfer.Prog.models_empty q78) q80) q82) :); have q101 := (fun (q84 : Reidx q78) (q85 : (i : ShelfModel.Sample) → { l : List (q79 (q84.run i) × Bool) // List.length l ≤ q81 (q84.run i) })
           (q86 : Rep q84.stage (I := q20) (α := fun (i : ShelfModel.Sample) => { l : List (q79 (q84.run i) × Bool) // List.length l ≤ q81 (q84.run i) }) nil q85) => have q99 := (fun (q87 : Reidx q84.stage)
           (q88 : (i : ShelfModel.Sample) → q79 (q84.run (q87.run i))) (q89 : Rep q87.stage j q88) => have q92 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
           { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) q20 _ nil _ (fun i => q85 (q87.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
           (@Rep.reidx _ _ _ J _ (Rep.reidx q80 q84) q87)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q78 _ _ n q81 q82 q84) q87)) (@Rep.reidx _ q20 _ _ q85 q86 q87) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
           ρ.1.1.2) J _ j _ q88 q92 q89 :); have q95 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q80 q84) q87)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q78 _ _ n q81 q82 q84) q87)) :); have q97 := (fun
           (q90 : ShelfModel.Sample → Bool) (q91 : Rep q87.stage b q90) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q90 q93 q91 :); have q96 := (Transfer.Prog.fits _ (fun
           (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) × Bool) => { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun ρ =>
           if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨(ρ.1.2, ρ.2) :: ρ.1.1.2.val, Eq.mpr (id q44) h⟩ else ρ.1.1.2) _ q20 _ q94 q95 :); (Transfer.doneBase q87.stage _ q96 :) :); (Transfer.dischargeFixed _ _ _ _ _
           (@Transfer.tr_std q87.stage Type Bool) q97 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q80 q84) q99 :) :); (Transfer.discharge _ _ q20 _ _ q83 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _
           (@Transfer.tr_std q78 Type ℕ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) Type) q104 :)
         have q120 := fun (q1 : ShelfModel.Stage) => have q118 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q116 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q115 := (fun (q6 : Reidx q1)
           (q7 : (i : ShelfModel.Sample) → q2 (q6.run i)) (q8 : Rep q6.stage j q7) => have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
           (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q6)) (@Rep.reidx q1 _ _ n q4 q5 q6)) :); have q74 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
           { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) q20 _ nil _ (fun i => ⟨[], of_eq_true q64⟩) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
           (@Rep.reidx q1 _ _ J q2 q3 q6)) (@Rep.reidx q1 _ _ n q4 q5 q6)) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q7 q74 q8 :); have q113 := (fun (q9 : ShelfModel.Sample → Bool)
           (q10 : Rep q6.stage b q9) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q9 q75 q10 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q76 :);
           have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ q76 :); have q108 := (Transfer.tr_eq _ _ (snoc nil j b) (cons j b nil) _ _ q77 q107 :); have q111 := (fun (q109 : ShelfModel.Sample) => @q0 (q2
           (q6.run q109)) (q4 (q6.run q109)) (q7 q109) (q9 q109) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q108 q111) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type Bool) q113 :) :);
           (Transfer.discharge _ _ _ _ _ q3 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q118 :)
         exact Transfer.doneClose _ _ q120); clear n J snoc_nil j b; intro J n j b); rfl

theorem snoc_cons {p : Path n J} (h : len p + 1 < n) (j : J) (b : fixed Bool)
    (k : J) (c : fixed Bool) :
    snoc (cons j b p) k c = cons j b (snoc p k c) := by
  (suffices q0 : ∀ {x9 : Type}, ∀ {x10 : ℕ}, ∀ {x11 : { l : List (x9 × Bool) // List.length l ≤ x10 }}, (@LT.lt ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (List.length x11.val) (@OfNat.ofNat ℕ
     (nat_lit 1) One.toOfNat1)) x10) → ∀ (x13 : x9), ∀ (x14 : Bool), ∀ (x15 : x9), ∀ (x16 : Bool), @Eq ({ l : List (x9 × Bool) // List.length l ≤ x10 }) (@dite ({ l : List (x9 × Bool) // List.length l ≤ x10 }) (List.length
     (if h : List.length x11.val < x10 then ⟨(x13, x14) :: x11.val, cons._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, x10⟩, x11⟩, x13⟩, x14⟩ h⟩ else x11).val < x10) _ (fun h => ⟨(if h : List.length x11.val < x10 then ⟨(x13, x14) :: x11.val, cons._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, x10⟩, x11⟩, x13⟩, x14⟩ h⟩ else x11).val ++ [(x15, x16)], snoc._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, x10⟩, if h : List.length x11.val < x10 then ⟨(x13, x14) :: x11.val, cons._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, x10⟩, x11⟩, x13⟩, x14⟩ h⟩ else x11⟩, x15⟩, x16⟩ h⟩) (fun h => if h : List.length x11.val < x10 then ⟨(x13, x14) :: x11.val, cons._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, x10⟩, x11⟩, x13⟩, x14⟩ h⟩ else x11)) (@dite
     ({ l : List (x9 × Bool) // List.length l ≤ x10 }) (List.length (if h : List.length x11.val < x10 then ⟨x11.val ++ [(x15, x16)], snoc._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, x10⟩, x11⟩, x15⟩, x16⟩ h⟩ else x11).val < x10) _ (fun h =>
     ⟨(x13, x14) :: (if h : List.length x11.val < x10 then ⟨x11.val ++ [(x15, x16)], snoc._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, x10⟩, x11⟩, x15⟩, x16⟩ h⟩ else x11).val, cons._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, x10⟩, if h : List.length x11.val < x10 then ⟨x11.val ++ [(x15, x16)], snoc._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, x10⟩, x11⟩, x15⟩, x16⟩ h⟩ else x11⟩, x13⟩, x14⟩ h⟩) (fun h => if h : List.length x11.val < x10 then
     ⟨x11.val ++ [(x15, x16)], snoc._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x9⟩, x10⟩, x11⟩, x15⟩, x16⟩ h⟩ else x11)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
      let q11 := Path n J
      have q28 := fun (q12 : ShelfModel.Stage) => have q26 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 J q13) => have q24 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12 n q15) =>
        have q17 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q12 _ _ _ _ n _ q15 (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ J _ q13 (@Transfer.Prog.models_empty q12) q14) q16) :); have q23 := (fun
        (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → { l : List (q13 (q18.run i) × Bool) // List.length l ≤ q15 (q18.run i) }) (q20 : Rep q18.stage p q19) => have q21 := (Transfer.Prog.models_push _ q6 q11 _ p _ q19
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q12 _ _ J q13 q14 q18)) (@Rep.reidx q12 _ _ n q15 q16 q18)) q20 :);
        have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q21 (@Transfer.tr_std q18.stage Type ℕ) :); (Transfer.doneBase q18.stage _ q22 :) :); (Transfer.discharge _ _ q11 _ _ q17 q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q26 :)
      let q64 := fun (ρ : Sigma q6) => ρ.1.1.2
      let q68 := fun (ρ : (_ : Sigma q64) × Bool) => { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }
      let q69 := fun (ρ : (_ : Sigma q64) × Bool) => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨ρ.1.1.2.val ++ [(ρ.1.2, ρ.2)], snoc._proof_1 ρ h⟩ else ρ.1.1.2
      have q80 := fun (q49 : ShelfModel.Stage) => have q78 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q49 J q50) => have q76 := (fun (q52 : ShelfModel.Sample → ℕ) (q53 : Rep q49 n q52) =>
        have q54 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q49 _ _ _ _ n _ q52 (@Transfer.Prog.models_push q49 (PUnit.{1}) _ _ _ J _ q50 (@Transfer.Prog.models_empty q49) q51) q53) :); have q75 := (fun
        (q55 : Reidx q49) (q56 : (i : ShelfModel.Sample) → { l : List (q50 (q55.run i) × Bool) // List.length l ≤ q52 (q55.run i) }) (q57 : Rep q55.stage (cons j b p) q56) => have q73 := (fun (q58 : Reidx q55.stage)
        (q59 : (i : ShelfModel.Sample) → (fun i => q50 (q55.run i)) (q58.run i)) (q60 : Rep q58.stage k q59) => have q63 := (Transfer.Prog.models_push _ q6 q11 _ (cons j b p) _ (fun i => q56 (q58.run i))
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q51 q55) q58)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q49 _ _ n q52 q53 q55) q58)) (@Rep.reidx _ q11 _ _ q56 q57 q58) :); have q65 := (Transfer.Prog.models_push _ q64 J _ k _ q59 q63 q60 :); have q67 := (Transfer.Prog.rep_readType _ q6 _ _
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q51 q55) q58)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q49 _ _ n q52 q53 q55) q58)) :); have q71 := (fun (q61 : ShelfModel.Sample → Bool) (q62 : Rep q58.stage c q61) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ c _ q61 q65 q62 :);
        (Transfer.doneBase q58.stage _ (Transfer.Prog.fits _ q68 q69 _ q11 _ q66 q67) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58.stage Type Bool) q71 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q51 q55) q73 :) :);
        (Transfer.discharge _ _ q11 _ _ q54 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 Type ℕ) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q78 :)
      let q103 := fun (ρ : (_ : Sigma q64) × Bool) => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨(ρ.1.2, ρ.2) :: ρ.1.1.2.val, cons._proof_1 ρ h⟩ else ρ.1.1.2
      have q114 := fun (q85 : ShelfModel.Stage) => have q112 := (fun (q86 : ShelfModel.Sample → Type) (q87 : Rep q85 J q86) => have q110 := (fun (q88 : ShelfModel.Sample → ℕ) (q89 : Rep q85 n q88) =>
        have q90 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q85 _ _ _ _ n _ q88 (@Transfer.Prog.models_push q85 (PUnit.{1}) _ _ _ J _ q86 (@Transfer.Prog.models_empty q85) q87) q89) :); have q109 := (fun
        (q91 : Reidx q85) (q92 : (i : ShelfModel.Sample) → { l : List (q86 (q91.run i) × Bool) // List.length l ≤ q88 (q91.run i) }) (q93 : Rep q91.stage p q92) => have q107 := (fun (q94 : Reidx q91.stage)
        (q95 : (i : ShelfModel.Sample) → (fun i => q86 (q91.run i)) (q94.run i)) (q96 : Rep q94.stage j q95) => have q99 := (Transfer.Prog.models_push _ q6 q11 _ p _ (fun i => q92 (q94.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q87 q91) q94)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q85 _ _ n q88 q89 q91) q94))
        (@Rep.reidx _ q11 _ p q92 q93 q94) :); have q100 := (Transfer.Prog.models_push _ q64 J _ j _ q95 q99 q96 :); have q102 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q87 q91) q94)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q85 _ _ n q88 q89 q91) q94)) :); have q105 := (fun (q97 : ShelfModel.Sample → Bool)
        (q98 : Rep q94.stage b q97) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q97 q100 q98 :); (Transfer.doneBase q94.stage _ (Transfer.Prog.fits _ q68 q103 _ q11 _ q101 q102) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q94.stage Type Bool) q105 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q87 q91) q107 :) :); (Transfer.discharge _ _ q11 _ _ q90 q109 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q85 Type ℕ) q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 (Type 1) Type) q112 :)
      have q151 := fun (q123 : ShelfModel.Stage) => have q149 := (fun (q124 : ShelfModel.Sample → Type) (q125 : Rep q123 J q124) => have q147 := (fun (q126 : ShelfModel.Sample → ℕ) (q127 : Rep q123 n q126) =>
        have q128 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q123 _ _ _ _ n _ q126 (@Transfer.Prog.models_push q123 (PUnit.{1}) _ _ _ J _ q124 (@Transfer.Prog.models_empty q123) q125) q127) :); have q146 := (fun
        (q129 : Reidx q123) (q130 : (i : ShelfModel.Sample) → { l : List (q124 (q129.run i) × Bool) // List.length l ≤ q126 (q129.run i) }) (q131 : Rep q129.stage (snoc p k c) q130) => have q144 := (fun (q132 : Reidx q129.stage)
        (q133 : (i : ShelfModel.Sample) → (fun i => q124 (q129.run i)) (q132.run i)) (q134 : Rep q132.stage j q133) => have q137 := (Transfer.Prog.models_push _ q6 q11 _ (snoc p k c) _ (fun i => q130 (q132.run i))
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q125 q129) q132)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q123 _ _ n q126 q127 q129) q132)) (@Rep.reidx _ q11 _ _ q130 q131 q132) :); have q138 := (Transfer.Prog.models_push _ q64 J _ j _ q133 q137 q134 :); have q140 := (Transfer.Prog.rep_readType _ q6 _ _
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q125 q129) q132)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q123 _ _ n q126 q127 q129) q132)) :); have q142 := (fun (q135 : ShelfModel.Sample → Bool) (q136 : Rep q132.stage b q135) => have q139 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q135 q138 q136 :);
        (Transfer.doneBase q132.stage _ (Transfer.Prog.fits _ q68 q103 _ q11 _ q139 q140) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132.stage Type Bool) q142 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q125 q129) q144 :) :); (Transfer.discharge _ _ q11 _ _ q128 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123 Type ℕ) q147 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123 (Type 1) Type) q149 :)
      have q180 := fun (q152 : ShelfModel.Stage) => have q178 := (fun (q153 : ShelfModel.Sample → Type) (q154 : Rep q152 J q153) => have q176 := (fun (q155 : ShelfModel.Sample → ℕ) (q156 : Rep q152 n q155) =>
        have q157 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q152 _ _ _ _ n _ q155 (@Transfer.Prog.models_push q152 (PUnit.{1}) _ _ _ J _ q153 (@Transfer.Prog.models_empty q152) q154) q156) :); have q175 := (fun
        (q158 : Reidx q152) (q159 : (i : ShelfModel.Sample) → { l : List (q153 (q158.run i) × Bool) // List.length l ≤ q155 (q158.run i) }) (q160 : Rep q158.stage p q159) => have q173 := (fun (q161 : Reidx q158.stage)
        (q162 : (i : ShelfModel.Sample) → (fun i => q153 (q158.run i)) (q161.run i)) (q163 : Rep q161.stage k q162) => have q166 := (Transfer.Prog.models_push _ q6 q11 _ p _ (fun i => q159 (q161.run i))
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q154 q158) q161)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q152 _ _ n q155 q156 q158) q161)) (@Rep.reidx _ q11 _ p q159 q160 q161) :); have q167 := (Transfer.Prog.models_push _ q64 J _ k _ q162 q166 q163 :); have q169 := (Transfer.Prog.rep_readType _ q6 _ _
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q154 q158) q161)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q152 _ _ n q155 q156 q158) q161)) :); have q171 := (fun (q164 : ShelfModel.Sample → Bool) (q165 : Rep q161.stage c q164) => have q168 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ c _ q164 q167 q165 :);
        (Transfer.doneBase q161.stage _ (Transfer.Prog.fits _ q68 q69 _ q11 _ q168 q169) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q161.stage Type Bool) q171 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q154 q158) q173 :) :); (Transfer.discharge _ _ q11 _ _ q157 q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q152 Type ℕ) q176 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q152 (Type 1) Type) q178 :)
      have q205 := fun (q1 : ShelfModel.Stage) => have q203 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q201 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.rep_readType _ q6 _ _
        (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q200 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → { l : List (q2 (q8.run i) × Bool) // List.length l ≤ q4 (q8.run i) }) (q10 : Rep q8.stage p q9) => have q29 := (Transfer.Prog.models_push _ q6 q11 _ p _ q9 (@Transfer.Prog.models_push _ _ _ _ _ n _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ J q2 q3 q8)) (@Rep.reidx q1 _ _ n q4 q5 q8)) q10 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q28) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len p) _ (fun i => List.length (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q31 (@Transfer.tr_std q8.stage ℕ 1) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (len p) 1) _ q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len p + 1) _ (fun i => List.length (q9 i).val + 1) (@Transfer.Prog.models_empty q8.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) q34 (Rep.reidx q5 q8) :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q35 :); have q199 := (fun (q37 : Reidx q8.stage) (q38 : ∀ (i : ShelfModel.Sample), List.length
        (q9 (q37.run i)).val + 1 < q4 (q8.run (q37.run i))) => have q197 := (fun (q39 : Reidx q37.stage) (q40 : (i : ShelfModel.Sample) → q2 (q8.run (q37.run (q39.run i)))) (q41 : Rep q39.stage j q40) => have q195 := (fun
        (q42 : ShelfModel.Sample → Bool) (q43 : Rep q39.stage b q42) => have q193 := (fun (q44 : Reidx q39.stage) (q45 : (i : ShelfModel.Sample) → q2 (q8.run (q37.run (q39.run (q44.run i))))) (q46 : Rep q44.stage k q45) =>
        have q81 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q8) q37) q39) q44 :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q37) q39) q44 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ J _ (fun i => q2 (q8.run (q37.run (q39.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run
        (q37.run (q39.run (q44.run i))))) q83 q81 :); have q115 := (Transfer.Prog.models_push _ q6 q11 _ p _ (fun i => q9 (q37.run (q39.run (q44.run i)))) q84 (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p _
        (@Rep.reidx _ q11 _ p q9 q10 q37) q39) q44) :); have q116 := (Transfer.Prog.models_push _ q64 J _ j _ (fun i => q40 (q44.run i)) q115 (Rep.reidx q41 q44) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Bool)
        (fixed Bool) _ b _ (fun i => q42 (q44.run i)) q116 (Rep.reidx q43 q44) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q114) _ q117 :); have q119 := (Transfer.Prog.models_push _ _ _ _
        (cons j b p) _ _ q84 q118 :); have q120 := (Transfer.Prog.models_push _ q64 J _ k _ q45 q119 q46 :); have q191 := (fun (q47 : ShelfModel.Sample → Bool) (q48 : Rep q44.stage c q47) => have q121 := (Transfer.Prog.models_push _
        (fun ρ => Bool) (fixed Bool) _ c _ q47 q120 q48 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q80) _ q121 :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q180) _
        (@Transfer.Prog.models_push _ _ _ _ _ c _ q47 (@Transfer.Prog.models_push _ _ q64 J _ k _ q45 q115 q46) q48) :); have q182 := (Transfer.Prog.models_push _ _ _ _ (snoc p k c) _ _ q84 q181 :);
        have q183 := (Transfer.Prog.models_push _ q64 J _ j _ (fun i => q40 (q44.run i)) q182 (Rep.reidx q41 q44) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => q42 (q44.run i)) q183
        (Rep.reidx q43 q44) :); have q185 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q151) _ q184 :); have q186 := (Transfer.tr_eq _ _ (snoc (cons j b p) k c) (cons j b (snoc p k c)) _ _ q122 q185 :); have q189 := (fun
        (q187 : ShelfModel.Sample) => q0 (q38 (q39.run (q44.run q187))) (q40 (q44.run q187)) (q42 (q44.run q187)) (q45 q187) (q47 q187) :); (Transfer.doneBase q44.stage _ (Transfer.finish _ _ q186 q189) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44.stage Type Bool) q191 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q37) q39) q193 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q39.stage Type Bool) q195 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q37) q197 :) :); (Transfer.dischargeProof _ _ _ h _ q36 q199 :) :); (Transfer.discharge _ _ q11 _ _ q7 q200 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q201 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q203 :)
      exact Transfer.doneClose _ _ q205); clear n J snoc_cons p h j b k c; intro J n p h j b k c)
  have : p.val.length < n := by omega
  simp [this,h]

abbrev Rule (I J : NSA.Obj.{0}) := fixed ℕ ⟶ᵢ I ⟶ᵢ J ⟶ᵢ fixed Bool ⟶ᵢ I

def target' {α β : Type} (r : ℕ → α → β → Bool → α) : List (β × Bool) → α → α
  | [], i => i
  | (j,b)::q, i => target' r q (r q.length i j b)

def target (r : Rule I J) (p : Path n J) (i : I) : I := Transfer.Prog.read
  ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool → (delta% (delta% ρ.1).2))) × ℕ) × { l : List ((delta% (delta% (delta% ρ.1).1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))
  (fun (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool → (delta% (delta% ρ.1).2))) × ℕ) × { l : List ((delta% (delta% (delta% ρ.1).1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) =>
  (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (fun
  (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool → (delta% (delta% ρ.1).2))) × ℕ) × { l : List ((delta% (delta% (delta% ρ.1).1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) =>
  target' (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2).val (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool → (delta% (delta% ρ.1).2))) × ℕ) × { l : List ((delta% (delta% (delta% ρ.1).1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) (fun
  (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool → (delta% (delta% ρ.1).2))) × ℕ) × { l : List ((delta% (delta% (delta% ρ.1).1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) =>
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) I (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool → (delta% (delta% ρ.1).2))) × ℕ) (fun
  (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool → (delta% (delta% ρ.1).2))) × ℕ) => { l : List ((delta% (delta% (delta% ρ.1).1).2) × Bool) // List.length l ≤ (delta% ρ.2) })
  (Path n J) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool → (delta% (delta% ρ.1).2))) (fun
  (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool → (delta% (delta% ρ.1).2))) => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
  (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ℕ → (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool → (delta% (delta% ρ.1).2)) (Rule I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) r) n) p) i) I (by
                                                            (set_option backward.isDefEq.respectTransparency false in
                                                             let q4 := GermKit.U.standard Type
                                                             have q48 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1)
                                                               (@Transfer.tr_std q1 Type ℕ) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                                               (@Transfer.tr_std q1 Type Bool) :); have q46 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2
                                                               (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               ρ.1.2 → ρ.2) _ _ q11 :); have q44 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5
                                                               (@Transfer.Prog.models_empty q1) q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr (fixed Bool) I) _ (fun i => Bool → q2 i) q9 q12 :);
                                                               have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr J (Arr (fixed Bool) I)) _
                                                               (fun i => q5 i → Bool → q2 i) q8 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Type) q4 _ (Arr I (Arr J (Arr (fixed Bool) I))) _ (fun i => q2 i → q5 i → Bool → q2 i) q7 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :);
                                                               have q43 := (fun (q19 : Reidx q1) (q20 : (i : ShelfModel.Sample) → ℕ → q2 (q19.run i) → q5 (q19.run i) → Bool → q2 (q19.run i)) (q21 : Rep q19.stage r q20) => have q41 := (fun
                                                               (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q19.stage n q22) => have q24 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                                                               { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ q22 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _
                                                               (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ J q5 q6 q19)) q23) :); have q40 := (fun (q25 : Reidx q19.stage)
                                                               (q26 : (i : ShelfModel.Sample) → { l : List (q5 (q19.run (q25.run i)) × Bool) // List.length l ≤ q22 (q25.run i) }) (q27 : Rep q25.stage p q26) => have q38 := (fun
                                                               (q28 : Reidx q25.stage) (q29 : (i : ShelfModel.Sample) → q2 (q19.run (q25.run (q28.run i)))) (q30 : Rep q28.stage i q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Type) q4 _ I _ (fun i => q2 (q19.run (q25.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q19) q25) q28) :);
                                                               have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q19.run (q25.run (q28.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q6 q19) q25) q28) :);
                                                               have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) (Rule I J) _ r _ (fun i => q20 (q25.run (q28.run i))) q32 (@Rep.reidx _ _ _ r _
                                                               (@Rep.reidx _ _ _ r q20 q21 q25) q28) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q22 (q25.run (q28.run i))) q33 (Rep.reidx
                                                               (Rep.reidx q23 q25) q28) :); have q35 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) =>
                                                               { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ (fun i => q26 (q28.run i)) q34 (@Rep.reidx _ _ _ p q26 q27 q28) :);
                                                               have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) I _ i _ q29 q35 q30 :); have q37 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.1.2) (fun ρ =>
                                                               target' ρ.1.1.1.2 ρ.1.2.val ρ.2) _ I _ q36 (Rep.reidx (Rep.reidx (Rep.reidx q3 q19) q25) q28) :); (Transfer.doneBase q28.stage _ q37 :) :); (Transfer.discharge _ _ _ _ _
                                                               (Rep.reidx (Rep.reidx q3 q19) q25) q38 :) :); (Transfer.discharge _ _ (Path n J) _ _ q24 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                               (@Transfer.tr_std q19.stage Type ℕ) q41 :) :); (Transfer.discharge _ _ (Rule I J) _ _ q18 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                               (Type 1) Type) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
                                                             exact Transfer.doneClose _ _ q48))

theorem target_cons (r : Rule I J) {p : Path n J} (h : len p < n) (j b i) :
    target r (cons j b p) i = target r p (r (len p) i j b) := by
  (suffices q0 : ∀ {J : Type} {n : ℕ} {p : { l // List.length l ≤ n }}, List.length p.val < n → ∀ {I : Type} (r : ℕ → I → J → Bool → I) (j : J) (b : Bool) (i : I), target' r (if h : List.length p.val < n then ⟨(j, b) :: p.val, cons._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, J⟩, n⟩, p⟩, j⟩, b⟩ h⟩ else p).val i = target' r p.val (r (List.length p.val) i j b) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q11 := Path n J
      have q28 := fun (q12 : ShelfModel.Stage) => have q26 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 J q13) => have q24 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12 n q15) => have q17 := (Transfer.Prog.rep_readType _
        (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q12 _ _ _ _ n _ q15 (@Transfer.Prog.models_push q12 (PUnit.{1}) _ q4 _ J _ q13
        (@Transfer.Prog.models_empty q12) q14) q16) :); have q23 := (fun (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → { l : List (q13 (q18.run i) × Bool) // List.length l ≤ q15 (q18.run i) }) (q20 : Rep q18.stage p q19) =>
        have q21 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) q11 _ p _ q19 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q12 q4 _ J q13 q14 q18)) (@Rep.reidx q12 _ _ n q15 q16 q18)) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _
        (fixed ℕ) _ q21 (@Transfer.tr_std q18.stage Type ℕ) :); (Transfer.doneBase q18.stage _ q22 :) :); (Transfer.discharge _ _ q11 _ _ q17 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q26 :)
      let q44 := Arr (fixed Bool) I
      let q47 := Arr J q44
      let q50 := Arr I q47
      let q56 := Rule I J
      have q113 := fun (q65 : ShelfModel.Stage) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q65) (@Transfer.tr_std q65 Type ℕ) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q65) (@Transfer.tr_std q65 Type Bool) :); have q111 := (fun (q66 : ShelfModel.Sample → Type)
        (q67 : Rep q65 I q66) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q66 (@Transfer.Prog.models_empty q65) q67 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q66 q73 q67 :);
        have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q109 := (fun (q68 : ShelfModel.Sample → Type) (q69 : Rep q65 J q68) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q68
        (@Transfer.Prog.models_empty q65) q69 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q44 _ (fun i => Bool → q66 i) q72 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => q68 i → Bool → q66 i) q71 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q50 _ (fun i => q66 i → q68 i → Bool → q66 i) q70 q79 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q80 :); have q108 := (fun (q82 : Reidx q65) (q83 : (i : ShelfModel.Sample) → ℕ → q66
        (q82.run i) → q68 (q82.run i) → Bool → q66 (q82.run i)) (q84 : Rep q82.stage r q83) => have q106 := (fun (q85 : ShelfModel.Sample → ℕ) (q86 : Rep q82.stage n q85) => have q87 := (Transfer.Prog.rep_readType _ (fun
        (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ q85 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q65 q4 _ J q68 q69 q82)) q86) :); have q105 := (fun (q88 : Reidx q82.stage) (q89 : (i : ShelfModel.Sample) → { l : List (q68 (q82.run (q88.run i)) × Bool) // List.length l ≤ q85 (q88.run i) }) (q90 : Rep q88.stage
        (cons j b p) q89) => have q103 := (fun (q91 : Reidx q88.stage) (q92 : (i : ShelfModel.Sample) → q66 (q82.run (q88.run (q91.run i)))) (q93 : Rep q91.stage i q92) => have q94 := (Rep.reidx (Rep.reidx (Rep.reidx q67 q82) q88) q91 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q66 (q82.run (q88.run (q91.run i)))) (@Transfer.Prog.models_empty q91.stage) q94 :); have q96 := (Rep.reidx (Rep.reidx (Rep.reidx q69 q82) q88) q91 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q68 (q82.run (q88.run (q91.run i)))) q95 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q56 _ r _ (fun i => q83
        (q88.run (q91.run i))) q97 (@Rep.reidx _ q56 _ r _ (@Rep.reidx _ q56 _ r q83 q84 q88) q91) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q85 (q88.run (q91.run i))) q98 (Rep.reidx
        (Rep.reidx q86 q88) q91) :); have q100 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) => { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) q11 _
        (cons j b p) _ (fun i => q89 (q91.run i)) q99 (@Rep.reidx _ q11 _ _ q89 q90 q91) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) I _ i _ q92 q100 q93 :); have q102 := (Transfer.Prog.fits _ (fun ρ =>
        ρ.1.1.1.1.1.2) (fun ρ => target' ρ.1.1.1.2 ρ.1.2.val ρ.2) _ I _ q101 q94 :); (Transfer.doneBase q91.stage _ q102 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q67 q82) q88) q103 :) :);
        (Transfer.discharge _ _ q11 _ _ q87 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82.stage Type ℕ) q106 :) :); (Transfer.discharge _ _ q56 _ _ q81 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q65 (Type 1) Type) q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 1) Type) q111 :)
      have q146 := fun {q138 : ℕ} {q139 : ℕ} [q140 : Preorder ℕ] [q141 : Add ℕ] [q142 : One ℕ] [q143 : SuccAddOrder ℕ] [q144 : @NoMaxOrder ℕ q140.toLT] => propext (@Order.add_one_le_iff _ q138 q139 _ _ _ _ q144)
      have q157 := fun (q120 : ShelfModel.Stage) => have q155 := (fun (q121 : ShelfModel.Sample → Type) (q122 : Rep q120 J q121) => have q153 := (fun (q123 : ShelfModel.Sample → ℕ) (q124 : Rep q120 n q123) =>
        have q125 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q120 _ _ _ _ n _ q123 (@Transfer.Prog.models_push q120
        (PUnit.{1}) _ q4 _ J _ q121 (@Transfer.Prog.models_empty q120) q122) q124) :); have q152 := (fun (q126 : Reidx q120) (q127 : (i : ShelfModel.Sample) → { l : List (q121 (q126.run i) × Bool) // List.length l ≤ q123 (q126.run i) })
        (q128 : Rep q126.stage p q127) => have q150 := (fun (q129 : Reidx q126.stage) (q130 : (i : ShelfModel.Sample) → q121 (q126.run (q129.run i))) (q131 : Rep q129.stage j q130) => have q134 := (Transfer.Prog.models_push _ (fun
        (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) q11 _ p _ (fun i => q127 (q129.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ J _ (Rep.reidx q122 q126) q129)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q120 _ _ n q123 q124 q126) q129)) (@Rep.reidx _ q11 _ p q127 q128 q129) :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q130 q134 q131 :); have q137 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
        { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ J _
        (Rep.reidx q122 q126) q129)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q120 _ _ n q123 q124 q126) q129)) :); have q148 := (fun (q132 : ShelfModel.Sample → Bool) (q133 : Rep q129.stage b q132) => have q136 := (Transfer.Prog.models_push _
        (fun ρ => Bool) (fixed Bool) _ b _ q132 q135 q133 :); have q147 := (Transfer.Prog.fits _ (fun (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) × Bool) =>
        { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun ρ => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨(ρ.1.2, ρ.2) :: ρ.1.1.2.val, Eq.mpr (id q146) h⟩ else ρ.1.1.2) _ q11 _ q136 q137 :);
        (Transfer.doneBase q129.stage _ q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q129.stage Type Bool) q148 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q122 q126) q150 :) :);
        (Transfer.discharge _ _ q11 _ _ q125 q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q120 Type ℕ) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q120 (Type 1) Type) q155 :)
      let q197 := ieval (ieval r (len p)) i
      let q198 := ieval q197 j
      let q199 := ieval q198 b
      have q219 := fun (q168 : ShelfModel.Stage) => have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q168) (@Transfer.tr_std q168 Type ℕ) :);
        have q176 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q168) (@Transfer.tr_std q168 Type Bool) :); have q217 := (fun (q169 : ShelfModel.Sample → Type)
        (q170 : Rep q168 I q169) => have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q169 (@Transfer.Prog.models_empty q168) q170 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q169 q176 q170 :);
        have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q177 :); have q215 := (fun (q171 : ShelfModel.Sample → Type) (q172 : Rep q168 J q171) => have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q171
        (@Transfer.Prog.models_empty q168) q172 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q44 _ (fun i => Bool → q169 i) q175 q178 :); have q180 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q179 :);
        have q181 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => q171 i → Bool → q169 i) q174 q180 :); have q182 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q181 :);
        have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q169 i → q171 i → Bool → q169 i) q173 q182 :); have q184 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q183 :); have q214 := (fun
        (q185 : Reidx q168) (q186 : (i : ShelfModel.Sample) → ℕ → q169 (q185.run i) → q171 (q185.run i) → Bool → q169 (q185.run i)) (q187 : Rep q185.stage r q186) => have q212 := (fun (q188 : ShelfModel.Sample → ℕ)
        (q189 : Rep q185.stage n q188) => have q190 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ q188
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q168 q4 _ J q171 q172 q185)) q189) :); have q211 := (fun (q191 : Reidx q185.stage)
        (q192 : (i : ShelfModel.Sample) → { l : List (q171 (q185.run (q191.run i)) × Bool) // List.length l ≤ q188 (q191.run i) }) (q193 : Rep q191.stage p q192) => have q209 := (fun (q194 : Reidx q191.stage)
        (q195 : (i : ShelfModel.Sample) → q169 (q185.run (q191.run (q194.run i)))) (q196 : Rep q194.stage q199 q195) => have q200 := (Rep.reidx (Rep.reidx (Rep.reidx q170 q185) q191) q194 :); have q201 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ I _ (fun i => q169 (q185.run (q191.run (q194.run i)))) (@Transfer.Prog.models_empty q194.stage) q200 :); have q202 := (Rep.reidx (Rep.reidx (Rep.reidx q172 q185) q191) q194 :);
        have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q171 (q185.run (q191.run (q194.run i)))) q201 q202 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q56 _ r _
        (fun i => q186 (q191.run (q194.run i))) q203 (@Rep.reidx _ q56 _ r _ (@Rep.reidx _ q56 _ r q186 q187 q191) q194) :); have q205 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q188 (q191.run (q194.run i))) q204
        (Rep.reidx (Rep.reidx q189 q191) q194) :); have q206 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) =>
        { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) q11 _ p _ (fun i => q192 (q194.run i)) q205 (@Rep.reidx _ q11 _ p q192 q193 q194) :); have q207 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.2) I _ q199 _ q195 q206 q196 :); have q208 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.1.2) (fun ρ => target' ρ.1.1.1.2 ρ.1.2.val ρ.2) _ I _ q207 q200 :); (Transfer.doneBase q194.stage _ q208 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q170 q185) q191) q209 :) :); (Transfer.discharge _ _ q11 _ _ q190 q211 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q185.stage Type ℕ) q212 :) :);
        (Transfer.discharge _ _ q56 _ _ q184 q214 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q168 (Type 1) Type) q215 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q168 (Type 1) Type) q217 :)
      have q264 := fun (q1 : ShelfModel.Stage) => have q262 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q260 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q7 := (Transfer.Prog.rep_readType _ (fun
        (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ J _ q2
        (@Transfer.Prog.models_empty q1) q3) q6) :); have q259 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → { l : List (q2 (q8.run i) × Bool) // List.length l ≤ q5 (q8.run i) }) (q10 : Rep q8.stage p q9) =>
        have q29 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) q11 _ p _ q9 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 q4 _ J q2 q3 q8)) (@Rep.reidx q1 _ _ n q5 q6 q8)) q10 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len p) _ (fun i => List.length (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
        (fun i => q5 (q8.run i)) q31 (Rep.reidx q6 q8) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q32 :); have q258 := (fun (q34 : Reidx q8.stage) (q35 : ∀ (i : ShelfModel.Sample), List.length (q9
        (q34.run i)).val < q5 (q8.run (q34.run i))) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage Type ℕ) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q8.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q3 q8) q34) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage Type Bool) :); have q256 := (fun (q36 : ShelfModel.Sample → Type) (q37 : Rep q34.stage I q36) =>
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q36 (@Transfer.Prog.models_empty q34.stage) q37 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q36 q41 q37 :);
        have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q44 _ (fun i => Bool → q36 i) q40 q43 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => q2 (q8.run (q34.run i)) → Bool → q36 i) q39 q46 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q36 i → q2 (q8.run (q34.run i)) → Bool → q36 i) q38 q49 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q255 := (fun
        (q53 : Reidx q34.stage) (q54 : (i : ShelfModel.Sample) → ℕ → q36 (q53.run i) → q2 (q8.run (q34.run (q53.run i))) → Bool → q36 (q53.run i)) (q55 : Rep q53.stage r q54) => have q253 := (fun (q57 : Reidx q53.stage)
        (q58 : (i : ShelfModel.Sample) → q2 (q8.run (q34.run (q53.run (q57.run i))))) (q59 : Rep q57.stage j q58) => have q118 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q34) q53) q57 :); have q251 := (fun
        (q60 : ShelfModel.Sample → Bool) (q61 : Rep q57.stage b q60) => have q249 := (fun (q62 : Reidx q57.stage) (q63 : (i : ShelfModel.Sample) → q36 (q53.run (q57.run (q62.run i)))) (q64 : Rep q62.stage i q63) => have q114 := (Rep.reidx
        (Rep.reidx (Rep.reidx q37 q53) q57) q62 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q36 (q53.run (q57.run (q62.run i)))) (@Transfer.Prog.models_empty q62.stage) q114 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q8.run (q34.run (q53.run (q57.run (q62.run i)))))) q115 (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q34) q53) q57) q62) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q56 _ r _ (fun i => q54 (q57.run (q62.run i))) q116 (Rep.reidx (@Rep.reidx _ q56 _ r q54 q55 q57) q62) :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q8.run (q34.run (q53.run (q57.run (q62.run i)))))) q117 (Rep.reidx q118 q62) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _
        (fun i => q2 (q8.run (q34.run (q53.run (q57.run (q62.run i)))))) (@Transfer.Prog.models_empty q62.stage) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q34) q53) q57) q62) :);
        have q159 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q8.run (q34.run (q53.run (q57.run (q62.run i)))))) q158 (Rep.reidx q118 q62) :); have q160 := (Rep.reidx (@Rep.reidx _ q11 _ p _
        (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p q9 q10 q34) q53) q57) q62 :); have q161 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) q11 _ p _
        (fun i => q9 (q34.run (q53.run (q57.run (q62.run i))))) q159 q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ (fun i => q58 (q62.run i)) q161 (@Rep.reidx _ J _ j q58 q59 q62) :);
        have q163 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => q60 (q62.run i)) q162 (Rep.reidx q61 q62) :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q157) _ q163 :);
        have q165 := (@Transfer.Prog.models_push q62.stage ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) (fun
        (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) => { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) q11 (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q56 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) r) n) (cons j b p) (fun i => ⟨⟨⟨⟨PUnit.unit, q36 (q53.run (q57.run (q62.run i)))⟩, q2 (q8.run (q34.run (q53.run
        (q57.run (q62.run i)))))⟩, q54 (q57.run (q62.run i))⟩, q5 (q8.run (q34.run (q53.run (q57.run (q62.run i)))))⟩) (fun i => if h : List.length (q9 (q34.run (q53.run (q57.run (q62.run i))))).val < q5 (q8.run (q34.run (q53.run (q57.run
        (q62.run i))))) then ⟨(q58 (q62.run i), q60 (q62.run i)) :: (q9 (q34.run (q53.run (q57.run (q62.run i))))).val, Eq.mpr (id q146) h⟩ else q9 (q34.run (q53.run (q57.run (q62.run i))))) q119 q164 :);
        have q166 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) I _ i _ q63 q165 q64 :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q113) _ q166 :); have q220 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q62.stage) (@Transfer.tr_std q62.stage Type Bool) :); have q221 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q36 (q53.run (q57.run
        (q62.run i)))) q220 q114 :); have q222 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q221 :); have q223 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q44 _ (fun i => Bool → q36 (q53.run (q57.run
        (q62.run i)))) q158 q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q62.stage) (@Transfer.tr_std q62.stage Type ℕ) :);
        have q225 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => q2 (q8.run (q34.run (q53.run (q57.run (q62.run i))))) → Bool → q36 (q53.run (q57.run (q62.run i)))) q115 (@Transfer.Prog.rep_readType _ _ _ _ _ q223) :);
        have q226 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q225 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q36 (q53.run (q57.run (q62.run i))) → q2 (q8.run (q34.run (q53.run
        (q57.run (q62.run i))))) → Bool → q36 (q53.run (q57.run (q62.run i)))) q224 q226 :); have q228 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) q50) _ r _ (fun i => q54 (q57.run (q62.run i))) q227 (Rep.reidx
        (@Rep.reidx _ q56 _ r q54 q55 q57) q62) :); have q229 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q161 :); have q230 := (@Transfer.Prog.models_push q62.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) q50) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ)) q50) r) (len p) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, q36 (q53.run (q57.run (q62.run i))) → q2 (q8.run (q34.run
        (q53.run (q57.run (q62.run i))))) → Bool → q36 (q53.run (q57.run (q62.run i)))⟩, q54 (q57.run (q62.run i))⟩) (fun i => List.length (q9 (q34.run (q53.run (q57.run (q62.run i))))).val) q228 q229 :);
        have q231 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q50 r (len p)) _ q230 :); have q232 := (@Transfer.Prog.models_push q62.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q50
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) q47) (ieval r (len p)) (fun i => ⟨⟨PUnit.unit, q36 (q53.run (q57.run (q62.run i)))⟩, q2 (q8.run
        (q34.run (q53.run (q57.run (q62.run i))))) → Bool → q36 (q53.run (q57.run (q62.run i)))⟩) (fun i => q54 (q57.run (q62.run i)) (List.length (q9 (q34.run (q53.run (q57.run (q62.run i))))).val)) q225 q231 :);
        have q233 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q63 q232 q64 :); have q234 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q47 (ieval r (len p)) i) _ q233 :);
        have q235 := (@Transfer.Prog.models_push q62.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q47 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty J) q44) q197 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q34.run (q53.run (q57.run (q62.run i)))))⟩, Bool → q36 (q53.run (q57.run (q62.run i)))⟩) (fun i => q54 (q57.run (q62.run i)) (List.length (q9 (q34.run
        (q53.run (q57.run (q62.run i))))).val) (q63 i)) q223 q234 :); have q236 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ (fun i => q58 (q62.run i)) q235 (@Rep.reidx _ J _ j q58 q59 q62) :);
        have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q44 q197 j) _ q236 :); have q238 := (@Transfer.Prog.models_push q62.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q44 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed Bool)) I) q198 (fun i => ⟨⟨PUnit.unit, Bool⟩, q36 (q53.run (q57.run (q62.run i)))⟩) (fun i => q54 (q57.run
        (q62.run i)) (List.length (q9 (q34.run (q53.run (q57.run (q62.run i))))).val) (q63 i) (q58 (q62.run i))) q221 q237 :); have q239 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed Bool) _ b _ (fun i => q60 (q62.run i)) q238
        (Rep.reidx q61 q62) :); have q240 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed Bool) I q198 b) _ q239 :); have q241 := (Transfer.Prog.models_push _ (fun
        (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) => { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) q11 _ p _ (fun i => q9 (q34.run (q53.run (q57.run (q62.run i))))) q119 q160 :);
        have q242 := (@Transfer.Prog.models_push q62.stage ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) × { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ => ρ.1.1.1.1.2) I
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) (fun ρ => { l // List.length l ≤ ρ.2 }) q11 (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) q56 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) r) n) p) q199 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q36 (q53.run (q57.run (q62.run i)))⟩, q2 (q8.run (q34.run (q53.run
        (q57.run (q62.run i)))))⟩, q54 (q57.run (q62.run i))⟩, q5 (q8.run (q34.run (q53.run (q57.run (q62.run i)))))⟩, q9 (q34.run (q53.run (q57.run (q62.run i))))⟩) (fun i => q54 (q57.run (q62.run i)) (List.length (q9 (q34.run (q53.run
        (q57.run (q62.run i))))).val) (q63 i) (q58 (q62.run i)) (q60 (q62.run i))) q241 q240 :); have q243 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q219) _ q242 :); have q244 := (Transfer.tr_eq _ _ (target r
        (cons j b p) i) (target r p q199) _ _ q167 q243 :); have q247 := (fun (q245 : ShelfModel.Sample) => @q0 _ _ _ (q35 (q53.run (q57.run (q62.run q245)))) (q36 (q53.run (q57.run (q62.run q245)))) (q54 (q57.run (q62.run q245))) (q58
        (q62.run q245)) (q60 (q62.run q245)) (q63 q245) :); (Transfer.doneBase q62.stage _ (Transfer.finish _ _ q244 q247) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q37 q53) q57) q249 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57.stage Type Bool) q251 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q34) q53) q253 :) :); (Transfer.discharge _ _ q56 _ _ q52 q255 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage (Type 1) Type) q256 :) :); (Transfer.dischargeProof _ _ _ h _ q33 q258 :) :); (Transfer.discharge _ _ q11 _ _ q7 q259 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q260 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q262 :)
      exact Transfer.doneClose _ _ q264); clear n I J target_cons r p h j b i; intro J n p h I r j b i); simp [h,target']

variable (n) [G.Small (Path n J)] [G.Small J] (r : Rule I J) (X : I → V.Sub)

/-- lattice-tree witness relation -/
def rel (t : ℕˢ) (i : I) : (Πₕ _ : Path n J, V).Sub :=
  let e := Hom.eval (fun _ : Path n J => V)
  (⋀ₕ p, (if len p = t then (e p).preimage (X (target r p i)) else ⊤)) ⊓
    (⋀ₕ p, if len p < t then
      ((∑ₕ j, e (snoc p j lft)) - e p).ker ⊓
        (⋀ₕ j, (e (snoc p j lft) - e (snoc p j rgt)).ker)
      else ⊤)

def game (t : ℕˢ) (i : I) : V.Sub :=
  (Hom.eval (fun _ : Path n J => V) nil).image (rel n r X t i)

set_option maxHeartbeats 4000000 in
theorem legal_rel : Legal (@rel G kx C) := by unfold rel; (set_option backward.isDefEq.respectTransparency false in
                                                           let q6 := internalSpace Dyn
                                                           let q7 := C.zoneSpace
                                                           let q8 := Space.prod q6 (Space.prod q7 q7)
                                                           let q13 := internalSpace Dyn
                                                           let q18 := GermKit.U.standard Type
                                                           let q39 := Space.hom q13 q7
                                                           let q59 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
                                                           let q202 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2
                                                           let q205 := fun (ρ : (_ : Sigma q202) × ℕ) => { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }
                                                           let q370 := fun (ρ : Sigma q59) => ρ.1.1.2
                                                           let q374 := fun (ρ : (_ : Sigma q370) × Bool) => { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }
                                                           let q375 := fun (ρ : (_ : Sigma q370) × Bool) => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨ρ.1.1.2.val ++ [(ρ.1.2, ρ.2)], snoc._proof_1 ρ h⟩ else ρ.1.1.2
                                                           let q540 := Space.hom q13 q39
                                                           let q543 := Space.hom q39 q540
                                                           let q546 := Space.hom q13 q543
                                                           let q549 := Space.hom (trivialSpace Unit) q546
                                                           let q552 := Space.hom (trivialSpace Unit) q549
                                                           let q555 := Space.hom q6 q552
                                                           let q558 := Space.hom q6 q555
                                                           exact fun (q1 : Probe) => have q560 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q557 := (fun (q9 : Probe)
                                                             (q10 : NSA.Obj.El (Arr q9.obj q2.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El (fixed ℕ)) (q12 : Plot q11) => have q554 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q9.obj))
                                                             (q16 : NSA.Obj.El.{3} (Probe.obj q14) → Obj.{0}) (q17 : Plot q16) => have q551 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q14.obj))
                                                             (q21 : NSA.Obj.El.{3} (Probe.obj q19) → Obj.{0}) (q22 : Plot q21) => have q548 := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q19.obj))
                                                             (q25 : ∀ (j : NSA.Obj.El q23.obj), Scale.Small G (Path (q11 (ieval q15 (ieval q20 (ieval q24 j)))) (q21 (ieval q24 j)))) (q26 : Plot q25) => have q545 := (fun (q27 : Probe)
                                                             (q28 : NSA.Obj.El (Arr q27.obj q23.obj)) (q29 : ∀ (j : NSA.Obj.El q27.obj), Scale.Small G (q21 (ieval q24 (ieval q28 j)))) (q30 : Plot q29) => have q542 := (fun (q31 : Probe)
                                                             (q32 : NSA.Obj.El (Arr q31.obj q27.obj)) (q33 : (j : NSA.Obj.El q31.obj) → NSA.Obj.El (Rule (q16 (ieval q20 (ieval q24 (ieval q28 (ieval q32 j))))) (q21 (ieval q24 (ieval q28
                                                             (ieval q32 j)))))) (q34 : Plot q33) => have q539 := (fun (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q31.obj)) (q37 : (j : NSA.Obj.El q35.obj) → NSA.Obj.El (q16 (ieval q20
                                                             (ieval q24 (ieval q28 (ieval q32 (ieval q36 j)))))) → Obj.Sub (q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 j))))))))) (q38 : Plot q37) =>
                                                             have q537 := (fun (q40 : Probe) (q41 : NSA.Obj.El (Arr q40.obj q35.obj)) (q42 : NSA.Obj.El q40.obj → NSA.Obj.El (fixed ℕ)) (q43 : Plot q42) =>
                                                             have q535 : (∀ (q44 : Probe) (q45 : NSA.Obj.El (Arr q44.obj q40.obj)) (q46 : (j : NSA.Obj.El q44.obj) → NSA.Obj.El (q16 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                               (ieval q41 (ieval q45 j))))))))), Plot q46 → Plot fun (i : NSA.Obj.El q44.obj) => (Sub.meet fun (p : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32
                                                               (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) => if len p = q42 (ieval q45 i) then Hom.preimage
                                                               (Hom.eval (fun (x : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28
                                                               (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))))) p)
                                                               (q37 (ieval q41 (ieval q45 i)) (target (q33 (ieval q36 (ieval q41 (ieval q45 i)))) p (q46 i))) else ⊤) ⊓ Sub.meet fun (p : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24
                                                               (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) => if len p < q42
                                                               (ieval q45 i) then Hom.ker ((Hom.sum fun (j : NSA.Obj.El (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))) => Hom.eval (fun (x : NSA.Obj.El (Path
                                                               (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                               (ieval q45 i))))))))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))))) (snoc p j lft)) - Hom.eval (fun
                                                               (x : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                               (ieval q41 (ieval q45 i))))))))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))))) p) ⊓ Sub.meet fun
                                                               (j : NSA.Obj.El (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))) => Hom.ker (Hom.eval (fun (x : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20
                                                               (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) => q4 (ieval q10
                                                               (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))))) (snoc p j lft) - Hom.eval (fun (x : NSA.Obj.El (Path (q11 (ieval q15
                                                               (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) => q4
                                                               (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))))) (snoc p j rgt)) else ⊤) := (fun (q44 : Probe) (q45 : NSA.Obj.El
                                                             (Arr q44.obj q40.obj)) (q46 : (j : NSA.Obj.El q44.obj) → NSA.Obj.El (q16 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 j)))))))))
                                                             (q47 : Plot q46) => have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q44 :); have q49 := (Plot.app
                                                             (@legal_ieval_const q44.obj q40.obj q45 q44) (plot_id q44) :); have q50 := (Plot.app (@legal_ieval_const q40.obj q35.obj q41 q44) q49 :); have q51 := (Plot.app
                                                             (@legal_ieval_const q35.obj q31.obj q36 q44) q50 :); have q52 := (Plot.app (@legal_ieval_const q31.obj q27.obj q32 q44) q51 :); have q53 := (Plot.app
                                                             (@legal_ieval_const q27.obj q23.obj q28 q44) q52 :); have q54 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q44) q53 :); have q55 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                             Type) q48 (Plot.app (Plot.asLegal q22 q44) q54) :); have q56 := (Plot.app (@legal_ieval_const q19.obj q14.obj q20 q44) q54 :); have q57 := (Plot.app
                                                             (@legal_ieval_const q14.obj q9.obj q15 q44) q56 :); have q58 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q55 (Plot.app (Plot.asLegal q12 q44) q57) :); let q60 := (fun i => Path
                                                             (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 i))))))) :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_pi G kx C q44) q60 (Transfer.Prog.plot_readType _ q59 q58) :); have q64 := (fun
                                                             (q62 : NSA.Obj.El q44.obj) => q25 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 q62))))) :); have q65 := (@Plot.app _ _ _ _ _ _ _ _ q61 q64 (@plot_proof q44 _ q64) :);
                                                             have q80 := (fun (q66 : Probe) (q67 : NSA.Obj.El (Arr q66.obj q44.obj)) (q68 : (j : NSA.Obj.El q66.obj) → NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28
                                                             (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q67 j)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q67 j))))))))))
                                                             (q69 : Plot q68) => have q70 := (Plot.app (@legal_ieval_const q66.obj q44.obj q67 q66) (plot_id q66) :); have q71 := (Plot.app (@legal_ieval_const q44.obj q40.obj q45 q66) q70 :);
                                                             have q72 := (Plot.app (@legal_ieval_const q40.obj q35.obj q41 q66) q71 :); have q73 := (Plot.app (@legal_ieval_const q35.obj q31.obj q36 q66) q72 :); have q74 := (Plot.app
                                                             (@legal_ieval_const q31.obj q27.obj q32 q66) q73 :); have q75 := (Plot.app (@legal_ieval_const q27.obj q23.obj q28 q66) q74 :); have q76 := (Plot.app
                                                             (@legal_ieval_const q23.obj q19.obj q24 q66) q75 :); have q77 := (Plot.app (@legal_ieval_const q19.obj q14.obj q20 q66) q76 :); have q78 := (Plot.app
                                                             (@legal_ieval_const q14.obj q9.obj q15 q66) q77 :); have q79 := (Plot.app (@legal_ieval_const q9.obj q2.obj q10 q66) q78 :); (Plot.app (Plot.asLegal q5 q66) q79 :) :);
                                                             let q81 := (fun i => NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32
                                                             (ieval q36 (ieval q41 (ieval q45 i)))))))) :); have q82 := (@plot_fun q44 q81 (fun i x => HX.Obj C) q13 q8 (fun i => instLawElInternalSpaceDyn (Path (q11 (ieval q15 (ieval q20
                                                             (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (fun i x =>
                                                             instLawProdInternalSpaceDynZoneSpace) (fun i x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))))) q80 :);
                                                             have q83 := (Plot.app (@Sub.legal_inf G kx C q44) (Plot.app q65 q82) :); have q84 := (@Plot.app _ _ _ _ _ _ _ _ (@Sub.legal_meet G kx C q44) q60
                                                             (Transfer.Prog.plot_readType _ q59 q58) :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ q84 q64 (@plot_proof q44 _ q64) :);
                                                             have q228 : (∀ (q86 : Probe) (q87 : NSA.Obj.El (Arr q86.obj q44.obj)) (q88 : (j : NSA.Obj.El q86.obj) → NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28
                                                               (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 j)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 j)))))))))), Plot q88 → Plot
                                                               fun i => if len (q88 i) = q42 (ieval q45 (ieval q87 i)) then Hom.preimage (Hom.eval (fun i_1 => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                               (ieval q41 (ieval q45 (ieval q87 i))))))))))) (q88 i)) (q37 (ieval q41 (ieval q45 (ieval q87 i))) (target (q33 (ieval q36 (ieval q41 (ieval q45 (ieval q87 i))))) (q88 i) (q46
                                                               (ieval q87 i)))) else ⊤) := (fun (q86 : Probe) (q87 : NSA.Obj.El (Arr q86.obj q44.obj)) (q88 : (j : NSA.Obj.El q86.obj) → NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24
                                                             (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 j)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 j))))))))))
                                                             (q89 : Plot q88) => have q90 := (@legal_auto _ _ _ (NSA.instAllLegalEl q18) (fixed ℕ) q86 :);
                                                             have q113 : (∀ (q91 : NSA.Obj.El q86.obj), Transfer.Prog.Fits (Sigma q59) (fun ρ => ℕ) (fun ρ => List.length ρ.snd.val) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) q59
                                                               (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 q91)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                               (ieval q41 (ieval q45 (ieval q87 q91))))))))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun x => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun x =>
                                                               Type) q18 Transfer.Prog.empty (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 q91))))))))) (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28
                                                               (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 q91))))))))))) (q88 q91)) (fixed ℕ)) := (fun (q91 : NSA.Obj.El q86.obj) => let q95 := (ieval q24 (ieval q28 (ieval q32
                                                             (ieval q36 (ieval q41 (ieval q45 (ieval q87 q91)))))) :); let q96 := (q21 q95 :); let q99 := (q11 (ieval q15 (ieval q20 q95)) :); let q104 := (Path q99 q96 :); have q112 := (fun
                                                             (q92 : ShelfModel.Stage) => have q110 := (fun (q93 : ShelfModel.Sample → Type) (q94 : Rep q92 q96 q93) => have q108 := (fun (q97 : ShelfModel.Sample → ℕ)
                                                             (q98 : Rep q92 q99 q97) => have q100 := (Transfer.Prog.rep_readType _ q59 _ _ (@Transfer.Prog.models_push q92 _ _ _ _ q99 _ q97 (@Transfer.Prog.models_push q92
                                                             (PUnit.{1}) _ q18 _ q96 _ q93 (@Transfer.Prog.models_empty q92) q94) q98) :); have q107 := (fun (q101 : Reidx q92)
                                                             (q102 : (i : ShelfModel.Sample) → { l : List (q93 (q101.run i) × Bool) // List.length l ≤ q97 (q101.run i) }) (q103 : Rep q101.stage (q88 q91) q102) =>
                                                             have q105 := (Transfer.Prog.models_push _ q59 q104 _ (q88 q91) _ q102 (@Transfer.Prog.models_push _ _ _ _ _ q99 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q96 _ _
                                                             (@Transfer.Prog.models_empty _) (@Rep.reidx q92 q18 _ q96 q93 q94 q101)) (@Rep.reidx q92 _ _ q99 q97 q98 q101)) q103 :); have q106 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
                                                             List.length ρ.2.val) _ (fixed ℕ) _ q105 (@Transfer.tr_std q101.stage Type ℕ) :); (Transfer.doneBase q101.stage _ q106 :) :); (Transfer.discharge _ _ q104 _ _ q100 q107 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℕ) q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 1) Type) q110 :) :);
                                                             (Transfer.doneClose _ _ q112 :) :); have q114 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q86 :); have q115 := (Plot.app
                                                             (@legal_ieval_const q86.obj q44.obj q87 q86) (plot_id q86) :); have q116 := (Plot.app (@legal_ieval_const q44.obj q40.obj q45 q86) q115 :); have q117 := (Plot.app
                                                             (@legal_ieval_const q40.obj q35.obj q41 q86) q116 :); have q118 := (Plot.app (@legal_ieval_const q35.obj q31.obj q36 q86) q117 :); have q119 := (Plot.app
                                                             (@legal_ieval_const q31.obj q27.obj q32 q86) q118 :); have q120 := (Plot.app (@legal_ieval_const q27.obj q23.obj q28 q86) q119 :); have q121 := (Plot.app
                                                             (@legal_ieval_const q23.obj q19.obj q24 q86) q120 :); have q122 := (Transfer.Prog.plot_push _ (fun ρ => Type) q114 (Plot.app (Plot.asLegal q22 q86) q121) :);
                                                             have q123 := (Plot.app (@legal_ieval_const q19.obj q14.obj q20 q86) q121 :); have q124 := (Plot.app (@legal_ieval_const q14.obj q9.obj q15 q86) q123 :);
                                                             have q125 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q122 (Plot.app (Plot.asLegal q12 q86) q124) :); have q126 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q113
                                                             (Transfer.Prog.plot_push _ q59 q125 q89) :); have q127 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q86) q90) (fun i => len (q88 i)) q126 :);
                                                             have q128 := (Plot.app q127 (Plot.app (Plot.asLegal q43 q86) q116) :); let q129 := (fun i => Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 (ieval q87 i)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 i)))))))) :); have q130 := (@Plot.app _ _ _ _ _ _ _ _
                                                             (@legal_pi G kx C q86) q129 (@Transfer.Prog.plot_readType q86 _ q59 _ q125) :); have q133 := (fun (q131 : NSA.Obj.El q86.obj) => q25 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 (ieval q87 q131)))))) :); have q134 := (@Plot.app _ _ _ _ _ _ _ _ q130 q133 (@plot_proof q86 _ q133) :); have q150 := (fun (q135 : Probe) (q136 : NSA.Obj.El
                                                             (Arr q135.obj q86.obj)) (q137 : (j : NSA.Obj.El q135.obj) → NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q87 (ieval q136 j))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 (ieval q136 j))))))))))) (q138 : Plot q137) =>
                                                             have q139 := (Plot.app (@legal_ieval_const q135.obj q86.obj q136 q135) (plot_id q135) :); have q140 := (Plot.app (@legal_ieval_const q86.obj q44.obj q87 q135) q139 :);
                                                             have q141 := (Plot.app (@legal_ieval_const q44.obj q40.obj q45 q135) q140 :); have q142 := (Plot.app (@legal_ieval_const q40.obj q35.obj q41 q135) q141 :); have q143 := (Plot.app
                                                             (@legal_ieval_const q35.obj q31.obj q36 q135) q142 :); have q144 := (Plot.app (@legal_ieval_const q31.obj q27.obj q32 q135) q143 :); have q145 := (Plot.app
                                                             (@legal_ieval_const q27.obj q23.obj q28 q135) q144 :); have q146 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q135) q145 :); have q147 := (Plot.app
                                                             (@legal_ieval_const q19.obj q14.obj q20 q135) q146 :); have q148 := (Plot.app (@legal_ieval_const q14.obj q9.obj q15 q135) q147 :); have q149 := (Plot.app
                                                             (@legal_ieval_const q9.obj q2.obj q10 q135) q148 :); (Plot.app (Plot.asLegal q5 q135) q149 :) :); have q151 := (@plot_fun q86 (fun i => NSA.Obj.El (Path (q11 (ieval q15 (ieval q20
                                                             (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 i)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q87 i)))))))))) (fun i x => HX.Obj C) q13 q8 (fun i => instLawElInternalSpaceDyn (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 (ieval q87 i)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 i)))))))))) (fun i x => instLawProdInternalSpaceDynZoneSpace)
                                                             (fun i i_1 => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 i))))))))))) q150 :); have q152 := (Plot.app
                                                             (@Hom.legal_preimage G kx C q86) (Plot.app q134 q151) :); have q153 := (Plot.app (@legal_ieval_const q9.obj q2.obj q10 q86) q124 :); have q154 := (Plot.app q152 (Plot.app
                                                             (Plot.asLegal q5 q86) q153) :); have q155 := (@Plot.app _ _ _ _ _ _ _ _ (@Hom.legal_eval G kx C q86) q129 (@Transfer.Prog.plot_readType q86 _ q59 _ q125) :);
                                                             have q156 := (@Plot.app _ _ _ _ _ _ _ _ q155 q133 (@plot_proof q86 _ q133) :); have q157 := (Plot.app q154 (Plot.app (Plot.app q156 q151) q89) :);
                                                             have q220 : (∀ (q158 : NSA.Obj.El q86.obj), Transfer.Prog.Fits ((ρ : Sigma q205) × ρ.fst.fst.fst.fst.snd) (fun ρ => ρ.fst.fst.fst.fst.fst.snd) (fun ρ =>
                                                               target' ρ.fst.fst.fst.snd ρ.fst.snd.val ρ.snd) (Transfer.Prog.push (Sigma q205) (fun ρ => ρ.fst.fst.fst.fst.snd) (q16 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                               (ieval q41 (ieval q45 (ieval q87 q158))))))))) (Transfer.Prog.push ((_ : Sigma q202) × ℕ) q205 (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                               (ieval q41 (ieval q45 (ieval q87 q158)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 q158))))))))) (Transfer.Prog.push (Sigma q202)
                                                               (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q202 (Rule (q16 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                               (ieval q87 q158))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 q158))))))))) (Transfer.Prog.push ((_ : Unit) × Type) (fun ρ =>
                                                               Type) q18 (Transfer.Prog.push Unit (fun ρ => Type) q18 Transfer.Prog.empty (q16 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                               (ieval q87 q158)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 q158))))))))) (q33 (ieval q36 (ieval q41 (ieval q45
                                                               (ieval q87 q158)))))) (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 q158))))))))))) (q88 q158)) (q46 (ieval q87 q158)))
                                                               (q16 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q87 q158)))))))))) := (fun (q158 : NSA.Obj.El q86.obj) => let q162 := (ieval q36
                                                             (ieval q41 (ieval q45 (ieval q87 q158))) :); let q163 := (ieval q24 (ieval q28 (ieval q32 q162)) :); let q164 := (ieval q20 q163 :); let q165 := (q16 q164 :);
                                                             let q168 := (q21 q163 :); let q175 := (Arr (fixed Bool) q165 :); let q178 := (Arr q168 q175 :); let q186 := (Rule q165 q168 :); let q189 := (q11 (ieval q15 q164) :);
                                                             let q194 := (Path q189 q168 :); have q219 := (fun (q159 : ShelfModel.Stage) => have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ (fixed ℕ) _ (fun i => ℕ)
                                                             (@Transfer.Prog.models_empty q159) (@Transfer.tr_std q159 Type ℕ) :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ (fixed Bool) _ (fun i => Bool)
                                                             (@Transfer.Prog.models_empty q159) (@Transfer.tr_std q159 Type Bool) :); have q217 := (fun (q160 : ShelfModel.Sample → Type) (q161 : Rep q159 q165 q160) =>
                                                             have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q165 _ q160 (@Transfer.Prog.models_empty q159) q161 :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Type) q18 _ q165 _ q160 q172 q161 :); have q174 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q173 :); have q215 := (fun (q166 : ShelfModel.Sample → Type)
                                                             (q167 : Rep q159 q168 q166) => have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q168 _ q166 (@Transfer.Prog.models_empty q159) q167 :);
                                                             have q176 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q175 _ (fun i => Bool → q160 i) q171 q174 :); have q177 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             ρ.1.2 → ρ.2) _ _ q176 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q178 _ (fun i => q166 i → Bool → q160 i) q170 q177 :);
                                                             have q180 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ (Arr q165 q178) _ (fun i =>
                                                             q160 i → q166 i → Bool → q160 i) q169 q180 :); have q182 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q181 :); have q214 := (fun (q183 : Reidx q159)
                                                             (q184 : (i : ShelfModel.Sample) → ℕ → q160 (q183.run i) → q166 (q183.run i) → Bool → q160 (q183.run i)) (q185 : Rep q183.stage (q33 q162) q184) => have q212 := (fun
                                                             (q187 : ShelfModel.Sample → ℕ) (q188 : Rep q183.stage q189 q187) => have q190 := (Transfer.Prog.rep_readType _ q59 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q189 _ q187
                                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q168 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q159 q18 _ q168 q166 q167 q183)) q188) :); have q211 := (fun
                                                             (q191 : Reidx q183.stage) (q192 : (i : ShelfModel.Sample) → { l : List ((fun (i : ShelfModel.Sample) => q166 (q183.run i)) (q191.run i) × Bool) // List.length l ≤ q187
                                                                                                                             (q191.run i) }) (q193 : Rep q191.stage (q88 q158) q192) => have q209 := (fun (q195 : Reidx q191.stage)
                                                             (q196 : (i : ShelfModel.Sample) → (fun i => (fun i => q160 (q183.run i)) (q191.run i)) (q195.run i)) (q197 : Rep q195.stage (q46 (ieval q87 q158)) q196) => have q198 := (Rep.reidx
                                                             (Rep.reidx (Rep.reidx q167 q183) q191) q195 :); have q199 := (Rep.reidx (Rep.reidx (Rep.reidx q161 q183) q191) q195 :); have q200 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Type) q18 _ q165 _ (fun i => (fun i => (fun i => q160 (q183.run i)) (q191.run i)) (q195.run i)) (@Transfer.Prog.models_empty q195.stage) q199 :);
                                                             have q201 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q168 _ (fun i => (fun i => (fun i => q166 (q183.run i)) (q191.run i)) (q195.run i)) q200 q198 :);
                                                             have q203 := (Transfer.Prog.models_push _ q202 q186 _ (q33 q162) _ (fun i => (fun i => q184 (q191.run i)) (q195.run i)) q201 (@Rep.reidx _ q186 _ _ _
                                                             (@Rep.reidx _ q186 _ _ q184 q185 q191) q195) :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q189 _ (fun i => (fun i => q187 (q191.run i))
                                                             (q195.run i)) q203 (Rep.reidx (Rep.reidx q188 q191) q195) :); have q206 := (Transfer.Prog.models_push _ q205 q194 _ (q88 q158) _ (fun i => q192 (q195.run i)) q204
                                                             (@Rep.reidx _ q194 _ _ q192 q193 q195) :); have q207 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) q165 _ (q46 (ieval q87 q158)) _ q196 q206 q197 :);
                                                             have q208 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.1.2) (fun ρ => target' ρ.1.1.1.2 ρ.1.2.val ρ.2) _ q165 _ q207 q199 :); (Transfer.doneBase q195.stage _ q208 :) :);
                                                             (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q161 q183) q191) q209 :) :); (Transfer.discharge _ _ q194 _ _ q190 q211 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                             (@Transfer.tr_std q183.stage Type ℕ) q212 :) :); (Transfer.discharge _ _ q186 _ _ q182 q214 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q159
                                                             (Type 1) Type) q215 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q159 (Type 1) Type) q217 :) :); (Transfer.doneClose _ _ q219 :) :);
                                                             have q221 := (Transfer.Prog.plot_push _ (fun ρ => Type) q114 (Plot.app (Plot.asLegal q17 q86) q123) :); have q222 := (Transfer.Prog.plot_push _ (fun ρ => Type) q221 (Plot.app
                                                             (Plot.asLegal q22 q86) q121) :); have q223 := (Transfer.Prog.plot_push _ q202 q222 (Plot.app (Plot.asLegal q34 q86) q118) :); have q224 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                             ℕ) q223 (Plot.app (Plot.asLegal q12 q86) q124) :); have q225 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.1.1.2) (Transfer.Prog.plot_push _ q205 q224 q89) (Plot.app
                                                             (Plot.asLegal q47 q86) q115) :); have q226 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.asLegal q38 q86) q117) (fun i => target (q33 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q87 i))))) (q88 i) (q46 (ieval q87 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q220 q225) :); have q227 := (Plot.app (@Sub.legal_top G kx C q86) (Plot.app q134 q151) :);
                                                             (plot_ite q128 (Plot.app q157 q226) q227 :) :); let q229 := (fun (i : NSA.Obj.El q44.obj) (x : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32
                                                             (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) => Obj.Sub (pi fun (x : NSA.Obj.El (Path (q11
                                                             (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 i))))))))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))))) :);
                                                             have q230 := (@plot_fun q44 q81 q229 q13 q7 (fun i => instLawElInternalSpaceDyn (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (fun i x => Sub.instLawZoneSpace) (fun i p => if len p = q42
                                                             (ieval q45 i) then Hom.preimage (Hom.eval (fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))))) p) (q37
                                                             (ieval q41 (ieval q45 i)) (target (q33 (ieval q36 (ieval q41 (ieval q45 i)))) p (q46 i))) else ⊤) q228 :); have q231 := (Plot.app q83 (Plot.app (Plot.app q85
                                                             (Plot.app q65 q82)) q230) :); have q532 : (∀ (q232 : Probe) (q233 : NSA.Obj.El (Arr q232.obj q44.obj)) (q234 : (j : NSA.Obj.El q232.obj) → NSA.Obj.El (Path (q11 (ieval q15
                                                                                             (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 j)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32
                                                                                             (ieval q36 (ieval q41 (ieval q45 (ieval q233 j)))))))))), Plot q234 → Plot fun i => if len (q234 i) < q42 (ieval q45 (ieval q233 i)) then Hom.ker
                                                                                             ((Hom.sum fun j => Hom.eval (fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                                                             (ieval q233 i))))))))))) (snoc (q234 i) j lft)) - Hom.eval (fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32
                                                                                             (ieval q36 (ieval q41 (ieval q45 (ieval q233 i))))))))))) (q234 i)) ⊓ Sub.meet fun j => Hom.ker (Hom.eval (fun x => q4 (ieval q10 (ieval q15
                                                                                             (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i))))))))))) (snoc (q234 i) j lft) - Hom.eval (fun x => q4
                                                                                             (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i))))))))))) (snoc
                                                                                             (q234 i) j rgt)) else ⊤) := (fun (q232 : Probe) (q233 : NSA.Obj.El (Arr q232.obj q44.obj)) (q234 : (j : NSA.Obj.El q232.obj) → NSA.Obj.El (Path
                                                             (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 j)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 (ieval q233 j)))))))))) (q235 : Plot q234) => have q236 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q232 :);
                                                             have q259 : (∀ (q237 : NSA.Obj.El q232.obj), Transfer.Prog.Fits (Sigma q59) (fun ρ => ℕ) (fun ρ => List.length ρ.snd.val) (Transfer.Prog.push
                                                               ((_ : (_ : PUnit.{1}) × Type) × ℕ) q59 (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 q237)))))))))) (q21
                                                               (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 q237))))))))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun x => ℕ) (fixed ℕ)
                                                               (Transfer.Prog.push PUnit.{1} (fun x => Type) q18 Transfer.Prog.empty (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 q237))))))))) (q11
                                                               (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 q237))))))))))) (q234 q237)) (fixed ℕ)) := (fun
                                                             (q237 : NSA.Obj.El q232.obj) => let q241 := (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 q237)))))) :); let q242 := (q21 q241 :); let q245 := (q11
                                                             (ieval q15 (ieval q20 q241)) :); let q250 := (Path q245 q242 :); have q258 := (fun (q238 : ShelfModel.Stage) => have q256 := (fun (q239 : ShelfModel.Sample → Type)
                                                             (q240 : Rep q238 q242 q239) => have q254 := (fun (q243 : ShelfModel.Sample → ℕ) (q244 : Rep q238 q245 q243) => have q246 := (Transfer.Prog.rep_readType _ q59 _ _
                                                             (@Transfer.Prog.models_push q238 _ _ _ _ q245 _ q243 (@Transfer.Prog.models_push q238 (PUnit.{1}) _ q18 _ q242 _ q239 (@Transfer.Prog.models_empty q238) q240) q244) :);
                                                             have q253 := (fun (q247 : Reidx q238) (q248 : (i : ShelfModel.Sample) → { l : List (q239 (q247.run i) × Bool) // List.length l ≤ q243 (q247.run i) }) (q249 : Rep q247.stage
                                                             (q234 q237) q248) => have q251 := (Transfer.Prog.models_push _ q59 q250 _ (q234 q237) _ q248 (@Transfer.Prog.models_push _ _ _ _ _ q245 _ _ (@Transfer.Prog.models_push _
                                                             (PUnit.{1}) _ q18 _ q242 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q238 q18 _ q242 q239 q240 q247)) (@Rep.reidx q238 _ _ q245 q243 q244 q247)) q249 :);
                                                             have q252 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q251 (@Transfer.tr_std q247.stage Type ℕ) :);
                                                             (Transfer.doneBase q247.stage _ q252 :) :); (Transfer.discharge _ _ q250 _ _ q246 q253 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q238 Type ℕ) q254 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q238 (Type 1) Type) q256 :) :); (Transfer.doneClose _ _ q258 :) :); have q260 := (Plot.app
                                                             (@legal_ieval_const q232.obj q44.obj q233 q232) (plot_id q232) :); have q261 := (Plot.app (@legal_ieval_const q44.obj q40.obj q45 q232) q260 :); have q262 := (Plot.app
                                                             (@legal_ieval_const q40.obj q35.obj q41 q232) q261 :); have q263 := (Plot.app (@legal_ieval_const q35.obj q31.obj q36 q232) q262 :); have q264 := (Plot.app
                                                             (@legal_ieval_const q31.obj q27.obj q32 q232) q263 :); have q265 := (Plot.app (@legal_ieval_const q27.obj q23.obj q28 q232) q264 :); have q266 := (Plot.app
                                                             (@legal_ieval_const q23.obj q19.obj q24 q232) q265 :); have q267 := (Transfer.Prog.plot_push _ (fun ρ => Type) q236 (Plot.app (Plot.asLegal q22 q232) q266) :);
                                                             have q268 := (Plot.app (@legal_ieval_const q19.obj q14.obj q20 q232) q266 :); have q269 := (Plot.app (@legal_ieval_const q14.obj q9.obj q15 q232) q268 :);
                                                             have q270 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q267 (Plot.app (Plot.asLegal q12 q232) q269) :); have q271 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q259
                                                             (Transfer.Prog.plot_push _ q59 q270 q235) :); have q272 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => len (q234 i)) q236 q271 :);
                                                             have q273 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q272 (Plot.app (Plot.asLegal q43 q232) q261) :); have q274 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q273 :);
                                                             let q275 := (fun i => Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i)))))))))) (q21 (ieval q24 (ieval q28
                                                             (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i)))))))) :); have q276 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_pi G kx C q232) q275
                                                             (@Transfer.Prog.plot_readType q232 _ q59 _ q270) :); have q279 := (fun (q277 : NSA.Obj.El q232.obj) => q25 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q233 q277)))))) :); have q280 := (@Plot.app _ _ _ _ _ _ _ _ q276 q279 (@plot_proof q232 _ q279) :); have q296 := (fun (q281 : Probe) (q282 : NSA.Obj.El
                                                             (Arr q281.obj q232.obj)) (q283 : (j : NSA.Obj.El q281.obj) → NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q233 (ieval q282 j))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q282 j))))))))))) (q284 : Plot q283) =>
                                                             have q285 := (Plot.app (@legal_ieval_const q281.obj q232.obj q282 q281) (plot_id q281) :); have q286 := (Plot.app (@legal_ieval_const q232.obj q44.obj q233 q281) q285 :);
                                                             have q287 := (Plot.app (@legal_ieval_const q44.obj q40.obj q45 q281) q286 :); have q288 := (Plot.app (@legal_ieval_const q40.obj q35.obj q41 q281) q287 :); have q289 := (Plot.app
                                                             (@legal_ieval_const q35.obj q31.obj q36 q281) q288 :); have q290 := (Plot.app (@legal_ieval_const q31.obj q27.obj q32 q281) q289 :); have q291 := (Plot.app
                                                             (@legal_ieval_const q27.obj q23.obj q28 q281) q290 :); have q292 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q281) q291 :); have q293 := (Plot.app
                                                             (@legal_ieval_const q19.obj q14.obj q20 q281) q292 :); have q294 := (Plot.app (@legal_ieval_const q14.obj q9.obj q15 q281) q293 :); have q295 := (Plot.app
                                                             (@legal_ieval_const q9.obj q2.obj q10 q281) q294 :); (Plot.app (Plot.asLegal q5 q281) q295 :) :); have q297 := (@plot_fun q232 (fun i => NSA.Obj.El (Path (q11 (ieval q15
                                                             (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q233 i)))))))))) (fun i x => HX.Obj C) q13 q8 (fun i => instLawElInternalSpaceDyn (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 (ieval q233 i)))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i)))))))))) (fun i x => instLawProdInternalSpaceDynZoneSpace)
                                                             (fun i x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i))))))))))) q296 :); have q298 := (Plot.app
                                                             (@Sub.legal_inf G kx C q232) (Plot.app q280 q297) :); have q299 := (Plot.app (@Hom.legal_ker G kx C q232) (Plot.app q280 q297) :); have q300 := (Plot.app
                                                             (@legal_ieval_const q9.obj q2.obj q10 q232) q269 :); have q301 := (Plot.app q299 (Plot.app (Plot.asLegal q5 q232) q300) :); have q302 := (Plot.app (@Hom.legal_sub G kx C q232)
                                                             (Plot.app q280 q297) :); have q303 := (Plot.app q302 (Plot.app (Plot.asLegal q5 q232) q300) :); have q304 := (Plot.app (@Hom.legal_sum G kx C q232) (Plot.app
                                                             (Plot.asLegal q22 q232) q266) :); have q307 := (fun (q305 : NSA.Obj.El q232.obj) => q29 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 q305))))) :);
                                                             have q308 := (@Plot.app _ _ _ _ _ _ _ _ q304 q307 (@plot_proof q232 _ q307) :); have q309 := (Plot.app (Plot.app q308 (Plot.app q280 q297)) (Plot.app
                                                             (Plot.asLegal q5 q232) q300) :); have q392 := (fun (q310 : Probe) (q311 : NSA.Obj.El (Arr q310.obj q232.obj)) (q312 : (j : NSA.Obj.El q310.obj) → NSA.Obj.El (q21 (ieval q24
                                                             (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 j)))))))))) (q313 : Plot q312) => have q314 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                             (Option Unit))) Transfer.Prog.empty q310 :); have q315 := (Plot.app (@legal_ieval_const q310.obj q232.obj q311 q310) (plot_id q310) :); have q316 := (Plot.app
                                                             (@legal_ieval_const q232.obj q44.obj q233 q310) q315 :); have q317 := (Plot.app (@legal_ieval_const q44.obj q40.obj q45 q310) q316 :); have q318 := (Plot.app
                                                             (@legal_ieval_const q40.obj q35.obj q41 q310) q317 :); have q319 := (Plot.app (@legal_ieval_const q35.obj q31.obj q36 q310) q318 :); have q320 := (Plot.app
                                                             (@legal_ieval_const q31.obj q27.obj q32 q310) q319 :); have q321 := (Plot.app (@legal_ieval_const q27.obj q23.obj q28 q310) q320 :); have q322 := (Plot.app
                                                             (@legal_ieval_const q23.obj q19.obj q24 q310) q321 :); have q323 := (Transfer.Prog.plot_push _ (fun ρ => Type) q314 (Plot.app (Plot.asLegal q22 q310) q322) :);
                                                             have q324 := (Plot.app (@legal_ieval_const q19.obj q14.obj q20 q310) q322 :); have q325 := (Plot.app (@legal_ieval_const q14.obj q9.obj q15 q310) q324 :);
                                                             have q326 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q323 (Plot.app (Plot.asLegal q12 q310) q325) :); have q327 := (@Plot.app _ _ _ _ _ _ _ _ (@Hom.legal_eval G kx C q310)
                                                             (fun i => Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 i))))))))))) (q21 (ieval q24 (ieval q28
                                                             (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 i)))))))))) (Transfer.Prog.plot_readType _ q59 q326) :); have q330 := (fun (q328 : NSA.Obj.El q310.obj) => q25
                                                             (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 q328))))))) :); have q331 := (@Plot.app _ _ _ _ _ _ _ _ q327 q330 (@plot_proof q310 _ q330) :);
                                                             have q348 := (fun (q332 : Probe) (q333 : NSA.Obj.El (Arr q332.obj q310.obj)) (q334 : (j : NSA.Obj.El q332.obj) → NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28
                                                             (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 (ieval q333 j)))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233
                                                             (ieval q311 (ieval q333 j)))))))))))) (q335 : Plot q334) => have q336 := (Plot.app (@legal_ieval_const q332.obj q310.obj q333 q332) (plot_id q332) :); have q337 := (Plot.app
                                                             (@legal_ieval_const q310.obj q232.obj q311 q332) q336 :); have q338 := (Plot.app (@legal_ieval_const q232.obj q44.obj q233 q332) q337 :); have q339 := (Plot.app
                                                             (@legal_ieval_const q44.obj q40.obj q45 q332) q338 :); have q340 := (Plot.app (@legal_ieval_const q40.obj q35.obj q41 q332) q339 :); have q341 := (Plot.app
                                                             (@legal_ieval_const q35.obj q31.obj q36 q332) q340 :); have q342 := (Plot.app (@legal_ieval_const q31.obj q27.obj q32 q332) q341 :); have q343 := (Plot.app
                                                             (@legal_ieval_const q27.obj q23.obj q28 q332) q342 :); have q344 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q332) q343 :); have q345 := (Plot.app
                                                             (@legal_ieval_const q19.obj q14.obj q20 q332) q344 :); have q346 := (Plot.app (@legal_ieval_const q14.obj q9.obj q15 q332) q345 :); have q347 := (Plot.app
                                                             (@legal_ieval_const q9.obj q2.obj q10 q332) q346 :); (Plot.app (Plot.asLegal q5 q332) q347 :) :); have q349 := (@plot_fun q310 (fun i => NSA.Obj.El (Path (q11 (ieval q15
                                                             (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 i))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 (ieval q233 (ieval q311 i))))))))))) (fun i x => HX.Obj C) q13 q8 (fun i => instLawElInternalSpaceDyn (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32
                                                             (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 i))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 i)))))))))))
                                                             (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233
                                                             (ieval q311 i)))))))))))) q348 :); have q387 : (∀ (q350 : NSA.Obj.El q310.obj), Transfer.Prog.Fits ((_ : Sigma q370) × Bool) q374 q375 (Transfer.Prog.push (Sigma q370) (fun ρ =>
                                                                                                  Bool) (fixed Bool) (Transfer.Prog.push (Sigma q59) q370 (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233
                                                                                                  (ieval q311 q350))))))))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) q59 (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28
                                                                                                  (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 q350))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                                                                  (ieval q41 (ieval q45 (ieval q233 (ieval q311 q350)))))))))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun x => ℕ) (fixed ℕ)
                                                                                                  (Transfer.Prog.push PUnit.{1} (fun x => Type) q18 Transfer.Prog.empty (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                                                                  (ieval q233 (ieval q311 q350)))))))))) (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                                                                  (ieval q233 (ieval q311 q350)))))))))))) (q234 (ieval q311 q350))) (q312 q350)) lft) (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28
                                                                                                  (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 q350))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                                                                  (ieval q41 (ieval q45 (ieval q233 (ieval q311 q350))))))))))) := (fun (q350 : NSA.Obj.El q310.obj) => let q354 := (ieval q24 (ieval q28
                                                             (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q311 q350))))))) :); let q355 := (q21 q354 :); let q358 := (q11 (ieval q15 (ieval q20 q354)) :);
                                                             let q363 := (Path q358 q355 :); have q386 := (fun (q351 : ShelfModel.Stage) => have q384 := (fun (q352 : ShelfModel.Sample → Type) (q353 : Rep q351 q355 q352) => have q382 := (fun
                                                             (q356 : ShelfModel.Sample → ℕ) (q357 : Rep q351 q358 q356) => have q359 := (Transfer.Prog.rep_readType _ q59 _ _ (@Transfer.Prog.models_push q351 _ _ _ _ q358 _ q356
                                                             (@Transfer.Prog.models_push q351 (PUnit.{1}) _ q18 _ q355 _ q352 (@Transfer.Prog.models_empty q351) q353) q357) :); have q381 := (fun (q360 : Reidx q351)
                                                             (q361 : (i : ShelfModel.Sample) → { l : List (q352 (q360.run i) × Bool) // List.length l ≤ q356 (q360.run i) }) (q362 : Rep q360.stage (q234 (ieval q311 q350)) q361) =>
                                                             have q379 := (fun (q364 : Reidx q360.stage) (q365 : (i : ShelfModel.Sample) → (fun i => q352 (q360.run i)) (q364.run i)) (q366 : Rep q364.stage (q312 q350) q365) =>
                                                             have q369 := (Transfer.Prog.models_push _ q59 q363 _ (q234 (ieval q311 q350)) _ (fun i => q361 (q364.run i)) (@Transfer.Prog.models_push _ _ _ _ _ q358 _ _
                                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q355 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q18 _ q355 _ (Rep.reidx q353 q360) q364)) (@Rep.reidx _ _ _ q358 _
                                                             (@Rep.reidx q351 _ _ q358 q356 q357 q360) q364)) (@Rep.reidx _ q363 _ _ q361 q362 q364) :); have q371 := (Transfer.Prog.models_push _ q370 q355 _ (q312 q350) _ q365 q369 q366 :);
                                                             have q373 := (Transfer.Prog.rep_readType _ q59 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q358 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q355 _ _
                                                             (@Transfer.Prog.models_empty _) (@Rep.reidx _ q18 _ q355 _ (Rep.reidx q353 q360) q364)) (@Rep.reidx _ _ _ q358 _ (@Rep.reidx q351 _ _ q358 q356 q357 q360) q364)) :);
                                                             have q377 := (fun (q367 : ShelfModel.Sample → Bool) (q368 : Rep q364.stage lft q367) => have q372 := (Transfer.Prog.models_push _ (fun ρ => Bool)
                                                             (fixed Bool) _ lft _ q367 q371 q368 :); have q376 := (Transfer.Prog.fits _ q374 q375 _ q363 _ q372 q373 :); (Transfer.doneBase q364.stage _ q376 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q364.stage Type Bool) q377 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q353 q360) q379 :) :);
                                                             (Transfer.discharge _ _ q363 _ _ q359 q381 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q351 Type ℕ) q382 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                             (@Transfer.tr_std q351 (Type 1) Type) q384 :) :); (Transfer.doneClose _ _ q386 :) :); have q388 := (Transfer.Prog.plot_push _ q59 q326 (Plot.app (Plot.asLegal q235 q310) q315) :);
                                                             have q389 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed Bool)) lft q310 :); have q390 := (Transfer.Prog.plot_push _ (fun ρ => Bool)
                                                             (Transfer.Prog.plot_push _ q370 q388 q313) q389 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q331 q349) (fun i => snoc (q234 (ieval q311 i)) (q312 i) lft)
                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q387 q390) :) :); let q393 := (fun i => NSA.Obj.El (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q233 i)))))))) :); have q394 := (@plot_fun q232 q393 (fun (i : NSA.Obj.El q232.obj) (x : NSA.Obj.El (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q233 i))))))))) => Hom (pi fun (i_1 : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i))))))))))
                                                             (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i)))))))))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                             (ieval q41 (ieval q45 (ieval q233 i))))))))))) (q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q233 i)))))))))))) q13 q7 (fun i => instLawElInternalSpaceDyn (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i))))))))) (fun i x =>
                                                             Hom.instLawZoneSpace) (fun i j => Hom.eval (fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i)))))))))))
                                                             (snoc (q234 i) j lft)) q392 :); have q395 := (@Plot.app _ _ _ _ _ _ _ _ (@Hom.legal_eval G kx C q232) q275 (@Transfer.Prog.plot_readType q232 _ q59 _ q270) :);
                                                             have q396 := (@Plot.app _ _ _ _ _ _ _ _ q395 q279 (@plot_proof q232 _ q279) :); have q397 := (Plot.app (Plot.app q303 (Plot.app q309 q394)) (Plot.app
                                                             (Plot.app q396 q297) q235) :); have q398 := (Plot.app (@Sub.legal_meet G kx C q232) (Plot.app (Plot.asLegal q22 q232) q266) :); have q399 := (@Plot.app _ _ _ _ _ _ _ _ q398 q307
                                                             (@plot_proof q232 _ q307) :); have q526 : (∀ (q400 : Probe) (q401 : NSA.Obj.El (Arr q400.obj q232.obj)) (q402 : (j : NSA.Obj.El q400.obj) → NSA.Obj.El (q21 (ieval q24 (ieval q28
                                                                                             (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 j)))))))))), Plot q402 → Plot fun i => Hom.ker (Hom.eval (fun i_1 => q4
                                                                                             (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 i)))))))))))) (snoc
                                                                                             (q234 (ieval q401 i)) (q402 i) lft) - Hom.eval (fun i_1 => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                                                             (ieval q41 (ieval q45 (ieval q233 (ieval q401 i)))))))))))) (snoc (q234 (ieval q401 i)) (q402 i) rgt))) := (fun (q400 : Probe) (q401 : NSA.Obj.El
                                                             (Arr q400.obj q232.obj)) (q402 : (j : NSA.Obj.El q400.obj) → NSA.Obj.El (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 j))))))))))
                                                             (q403 : Plot q402) => have q404 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q400 :); have q405 := (Plot.app
                                                             (@legal_ieval_const q400.obj q232.obj q401 q400) (plot_id q400) :); have q406 := (Plot.app (@legal_ieval_const q232.obj q44.obj q233 q400) q405 :); have q407 := (Plot.app
                                                             (@legal_ieval_const q44.obj q40.obj q45 q400) q406 :); have q408 := (Plot.app (@legal_ieval_const q40.obj q35.obj q41 q400) q407 :); have q409 := (Plot.app
                                                             (@legal_ieval_const q35.obj q31.obj q36 q400) q408 :); have q410 := (Plot.app (@legal_ieval_const q31.obj q27.obj q32 q400) q409 :); have q411 := (Plot.app
                                                             (@legal_ieval_const q27.obj q23.obj q28 q400) q410 :); have q412 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q400) q411 :); have q413 := (Transfer.Prog.plot_push _
                                                             (fun ρ => Type) q404 (Plot.app (Plot.asLegal q22 q400) q412) :); have q414 := (Plot.app (@legal_ieval_const q19.obj q14.obj q20 q400) q412 :); have q415 := (Plot.app
                                                             (@legal_ieval_const q14.obj q9.obj q15 q400) q414 :); have q416 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q413 (Plot.app (Plot.asLegal q12 q400) q415) :); let q417 := (fun i =>
                                                             Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 i))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32
                                                             (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 i))))))))) :); have q418 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_pi G kx C q400) q417
                                                             (Transfer.Prog.plot_readType _ q59 q416) :); have q421 := (fun (q419 : NSA.Obj.El q400.obj) => q25 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233
                                                             (ieval q401 q419))))))) :); have q422 := (@Plot.app _ _ _ _ _ _ _ _ q418 q421 (@plot_proof q400 _ q421) :); have q439 := (fun (q423 : Probe) (q424 : NSA.Obj.El
                                                             (Arr q423.obj q400.obj)) (q425 : (j : NSA.Obj.El q423.obj) → NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q233 (ieval q401 (ieval q424 j)))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 (ieval q424 j))))))))))))
                                                             (q426 : Plot q425) => have q427 := (Plot.app (@legal_ieval_const q423.obj q400.obj q424 q423) (plot_id q423) :); have q428 := (Plot.app
                                                             (@legal_ieval_const q400.obj q232.obj q401 q423) q427 :); have q429 := (Plot.app (@legal_ieval_const q232.obj q44.obj q233 q423) q428 :); have q430 := (Plot.app
                                                             (@legal_ieval_const q44.obj q40.obj q45 q423) q429 :); have q431 := (Plot.app (@legal_ieval_const q40.obj q35.obj q41 q423) q430 :); have q432 := (Plot.app
                                                             (@legal_ieval_const q35.obj q31.obj q36 q423) q431 :); have q433 := (Plot.app (@legal_ieval_const q31.obj q27.obj q32 q423) q432 :); have q434 := (Plot.app
                                                             (@legal_ieval_const q27.obj q23.obj q28 q423) q433 :); have q435 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q423) q434 :); have q436 := (Plot.app
                                                             (@legal_ieval_const q19.obj q14.obj q20 q423) q435 :); have q437 := (Plot.app (@legal_ieval_const q14.obj q9.obj q15 q423) q436 :); have q438 := (Plot.app
                                                             (@legal_ieval_const q9.obj q2.obj q10 q423) q437 :); (Plot.app (Plot.asLegal q5 q423) q438 :) :); have q440 := (@plot_fun q400 (fun i => NSA.Obj.El (Path (q11 (ieval q15
                                                             (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 i))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 (ieval q233 (ieval q401 i))))))))))) (fun i x => HX.Obj C) q13 q8 (fun i => instLawElInternalSpaceDyn (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32
                                                             (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 i))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 i)))))))))))
                                                             (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233
                                                             (ieval q401 i)))))))))))) q439 :); have q441 := (Plot.app (@Hom.legal_ker G kx C q400) (Plot.app q422 q440) :); have q442 := (Plot.app
                                                             (@legal_ieval_const q9.obj q2.obj q10 q400) q415 :); have q443 := (Plot.app q441 (Plot.app (Plot.asLegal q5 q400) q442) :); have q444 := (Plot.app (@Hom.legal_sub G kx C q400)
                                                             (Plot.app q422 q440) :); have q445 := (Plot.app q444 (Plot.app (Plot.asLegal q5 q400) q442) :); have q446 := (@Plot.app _ _ _ _ _ _ _ _ (@Hom.legal_eval G kx C q400) q417
                                                             (Transfer.Prog.plot_readType _ q59 q416) :); have q447 := (@Plot.app _ _ _ _ _ _ _ _ q446 q421 (@plot_proof q400 _ q421) :);
                                                             have q482 : (∀ (q448 : NSA.Obj.El q400.obj), Transfer.Prog.Fits ((_ : Sigma q370) × Bool) q374 q375 (Transfer.Prog.push (Sigma q370) (fun ρ => Bool) (fixed Bool)
                                                               (Transfer.Prog.push (Sigma q59) q370 (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 q448))))))))) (Transfer.Prog.push
                                                               ((_ : (_ : PUnit.{1}) × Type) × ℕ) q59 (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 q448)))))))))))
                                                               (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 q448)))))))))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun x => ℕ) (fixed ℕ)
                                                               (Transfer.Prog.push PUnit.{1} (fun x => Type) q18 Transfer.Prog.empty (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233
                                                               (ieval q401 q448)))))))))) (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 q448)))))))))))) (q234
                                                               (ieval q401 q448))) (q402 q448)) lft) (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 q448)))))))))))
                                                               (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 q448))))))))))) := (fun (q448 : NSA.Obj.El q400.obj) => let q452 := (ieval q24
                                                             (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 q448))))))) :); let q453 := (q21 q452 :); let q456 := (q11 (ieval q15 (ieval q20 q452)) :);
                                                             let q461 := (Path q456 q453 :); have q481 := (fun (q449 : ShelfModel.Stage) => have q479 := (fun (q450 : ShelfModel.Sample → Type) (q451 : Rep q449 q453 q450) => have q477 := (fun
                                                             (q454 : ShelfModel.Sample → ℕ) (q455 : Rep q449 q456 q454) => have q457 := (Transfer.Prog.rep_readType _ q59 _ _ (@Transfer.Prog.models_push q449 _ _ _ _ q456 _ q454
                                                             (@Transfer.Prog.models_push q449 (PUnit.{1}) _ q18 _ q453 _ q450 (@Transfer.Prog.models_empty q449) q451) q455) :); have q476 := (fun (q458 : Reidx q449)
                                                             (q459 : (i : ShelfModel.Sample) → { l : List (q450 (q458.run i) × Bool) // List.length l ≤ q454 (q458.run i) }) (q460 : Rep q458.stage (q234 (ieval q401 q448)) q459) =>
                                                             have q474 := (fun (q462 : Reidx q458.stage) (q463 : (i : ShelfModel.Sample) → (fun i => q450 (q458.run i)) (q462.run i)) (q464 : Rep q462.stage (q402 q448) q463) =>
                                                             have q467 := (Transfer.Prog.models_push _ q59 q461 _ (q234 (ieval q401 q448)) _ (fun i => q459 (q462.run i)) (@Transfer.Prog.models_push _ _ _ _ _ q456 _ _
                                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q453 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q18 _ q453 _ (Rep.reidx q451 q458) q462)) (@Rep.reidx _ _ _ q456 _
                                                             (@Rep.reidx q449 _ _ q456 q454 q455 q458) q462)) (@Rep.reidx _ q461 _ _ q459 q460 q462) :); have q468 := (Transfer.Prog.models_push _ q370 q453 _ (q402 q448) _ q463 q467 q464 :);
                                                             have q470 := (Transfer.Prog.rep_readType _ q59 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q456 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q453 _ _
                                                             (@Transfer.Prog.models_empty _) (@Rep.reidx _ q18 _ q453 _ (Rep.reidx q451 q458) q462)) (@Rep.reidx _ _ _ q456 _ (@Rep.reidx q449 _ _ q456 q454 q455 q458) q462)) :);
                                                             have q472 := (fun (q465 : ShelfModel.Sample → Bool) (q466 : Rep q462.stage lft q465) => have q469 := (Transfer.Prog.models_push _ (fun ρ => Bool)
                                                             (fixed Bool) _ lft _ q465 q468 q466 :); have q471 := (Transfer.Prog.fits _ q374 q375 _ q461 _ q469 q470 :); (Transfer.doneBase q462.stage _ q471 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q462.stage Type Bool) q472 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q451 q458) q474 :) :);
                                                             (Transfer.discharge _ _ q461 _ _ q457 q476 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q449 Type ℕ) q477 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                             (@Transfer.tr_std q449 (Type 1) Type) q479 :) :); (Transfer.doneClose _ _ q481 :) :); have q483 := (Transfer.Prog.plot_push _ q59 q416 (Plot.app (Plot.asLegal q235 q400) q405) :);
                                                             have q484 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed Bool)) lft q400 :); have q485 := (Transfer.Prog.plot_push _ (fun ρ => Bool)
                                                             (Transfer.Prog.plot_push _ q370 q483 q403) q484 :); have q486 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q447 q440) (fun i => snoc (q234 (ieval q401 i)) (q402 i) lft)
                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q482 q485) :); have q521 : (∀ (q487 : NSA.Obj.El q400.obj), Transfer.Prog.Fits ((_ : Sigma q370) × Bool) q374 q375 (Transfer.Prog.push
                                                                                                                    (Sigma q370) (fun ρ => Bool) (fixed Bool) (Transfer.Prog.push (Sigma q59) q370 (q21 (ieval q24 (ieval q28 (ieval q32
                                                                                                                    (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 q487))))))))) (Transfer.Prog.push
                                                                                                                    ((_ : (_ : PUnit.{1}) × Type) × ℕ) q59 (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                                                                                    (ieval q41 (ieval q45 (ieval q233 (ieval q401 q487))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                                                                                    (ieval q45 (ieval q233 (ieval q401 q487)))))))))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun x => ℕ) (fixed ℕ)
                                                                                                                    (Transfer.Prog.push PUnit.{1} (fun x => Type) q18 Transfer.Prog.empty (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                                                                                    (ieval q41 (ieval q45 (ieval q233 (ieval q401 q487)))))))))) (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32
                                                                                                                    (ieval q36 (ieval q41 (ieval q45 (ieval q233 (ieval q401 q487)))))))))))) (q234 (ieval q401 q487))) (q402 q487)) rgt) (Path
                                                                                                                    (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233
                                                                                                                    (ieval q401 q487))))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233
                                                                                                                    (ieval q401 q487))))))))))) := (fun (q487 : NSA.Obj.El q400.obj) => let q491 := (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                             (ieval q41 (ieval q45 (ieval q233 (ieval q401 q487))))))) :); let q492 := (q21 q491 :); let q495 := (q11 (ieval q15 (ieval q20 q491)) :); let q500 := (Path q495 q492 :);
                                                             have q520 := (fun (q488 : ShelfModel.Stage) => have q518 := (fun (q489 : ShelfModel.Sample → Type) (q490 : Rep q488 q492 q489) => have q516 := (fun (q493 : ShelfModel.Sample → ℕ)
                                                             (q494 : Rep q488 q495 q493) => have q496 := (Transfer.Prog.rep_readType _ q59 _ _ (@Transfer.Prog.models_push q488 _ _ _ _ q495 _ q493 (@Transfer.Prog.models_push q488
                                                             (PUnit.{1}) _ q18 _ q492 _ q489 (@Transfer.Prog.models_empty q488) q490) q494) :); have q515 := (fun (q497 : Reidx q488)
                                                             (q498 : (i : ShelfModel.Sample) → { l : List (q489 (q497.run i) × Bool) // List.length l ≤ q493 (q497.run i) }) (q499 : Rep q497.stage (q234 (ieval q401 q487)) q498) =>
                                                             have q513 := (fun (q501 : Reidx q497.stage) (q502 : (i : ShelfModel.Sample) → (fun i => q489 (q497.run i)) (q501.run i)) (q503 : Rep q501.stage (q402 q487) q502) =>
                                                             have q506 := (Transfer.Prog.models_push _ q59 q500 _ (q234 (ieval q401 q487)) _ (fun i => q498 (q501.run i)) (@Transfer.Prog.models_push _ _ _ _ _ q495 _ _
                                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q492 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q18 _ q492 _ (Rep.reidx q490 q497) q501)) (@Rep.reidx _ _ _ q495 _
                                                             (@Rep.reidx q488 _ _ q495 q493 q494 q497) q501)) (@Rep.reidx _ q500 _ _ q498 q499 q501) :); have q507 := (Transfer.Prog.models_push _ q370 q492 _ (q402 q487) _ q502 q506 q503 :);
                                                             have q509 := (Transfer.Prog.rep_readType _ q59 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q495 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q492 _ _
                                                             (@Transfer.Prog.models_empty _) (@Rep.reidx _ q18 _ q492 _ (Rep.reidx q490 q497) q501)) (@Rep.reidx _ _ _ q495 _ (@Rep.reidx q488 _ _ q495 q493 q494 q497) q501)) :);
                                                             have q511 := (fun (q504 : ShelfModel.Sample → Bool) (q505 : Rep q501.stage rgt q504) => have q508 := (Transfer.Prog.models_push _ (fun ρ => Bool)
                                                             (fixed Bool) _ rgt _ q504 q507 q505 :); have q510 := (Transfer.Prog.fits _ q374 q375 _ q500 _ q508 q509 :); (Transfer.doneBase q501.stage _ q510 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q501.stage Type Bool) q511 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q490 q497) q513 :) :);
                                                             (Transfer.discharge _ _ q500 _ _ q496 q515 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q488 Type ℕ) q516 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                             (@Transfer.tr_std q488 (Type 1) Type) q518 :) :); (Transfer.doneClose _ _ q520 :) :); have q522 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed Bool)) rgt q400 :);
                                                             have q523 := (Transfer.Prog.plot_push _ (fun ρ => Bool) (Transfer.Prog.plot_push _ q370 q483 q403) q522 :); have q524 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q447 q440) (fun i =>
                                                             snoc (q234 (ieval q401 i)) (q402 i) rgt) (@Transfer.Prog.plot_read _ _ _ _ _ _ q521 q523) :); (Plot.app q443 (Plot.app (Plot.app q445 q486) q524) :) :);
                                                             have q527 := (@plot_fun q232 q393 (fun (i : NSA.Obj.El q232.obj) (x : NSA.Obj.El (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i))))))))) =>
                                                             Obj.Sub (pi fun (i_1 : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i)))))))))) (q21 (ieval q24
                                                             (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i)))))))))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 (ieval q233 i)))))))))))) q13 q7 (fun i => instLawElInternalSpaceDyn (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 (ieval q233 i)))))))))
                                                             (fun i x => Sub.instLawZoneSpace) (fun i j => Hom.ker (Hom.eval (fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q233 i))))))))))) (snoc (q234 i) j lft) - Hom.eval (fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45
                                                             (ieval q233 i))))))))))) (snoc (q234 i) j rgt))) q526 :); have q528 := (Plot.app (Plot.app q399 (Plot.app q280 q297)) q527 :); have q529 := (Plot.app (Plot.app q298
                                                             (Plot.app q301 q397)) q528 :); have q530 := (Plot.app (@Sub.legal_top G kx C q232) (Plot.app q280 q297) :); (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLT (len (q234 i))
                                                             (q42 (ieval q45 (ieval q233 i)))) _ _ q274 q529 q530 :) :); have q533 := (@plot_fun q44 q81 q229 q13 q7 (fun i => instLawElInternalSpaceDyn (Path (q11 (ieval q15 (ieval q20
                                                             (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))) (fun i x =>
                                                             Sub.instLawZoneSpace) (fun i p => if len p < q42 (ieval q45 i) then Hom.ker ((Hom.sum fun j => Hom.eval (fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28
                                                             (ieval q32 (ieval q36 (ieval q41 (ieval q45 i)))))))))) (snoc p j lft)) - Hom.eval (fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                             (ieval q41 (ieval q45 i)))))))))) p) ⊓ Sub.meet fun j => Hom.ker (Hom.eval (fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41
                                                             (ieval q45 i)))))))))) (snoc p j lft) - Hom.eval (fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 (ieval q45 i))))))))))
                                                             (snoc p j rgt)) else ⊤) q532 :); (Plot.app q231 (Plot.app (Plot.app q85 (Plot.app q65 q82)) q533) :) :); (@plot_fun q40 (fun i => NSA.Obj.El (q16 (ieval q20 (ieval q24 (ieval q28
                                                             (ieval q32 (ieval q36 (ieval q41 i)))))))) (fun (i : NSA.Obj.El q40.obj) (x : NSA.Obj.El (q16 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 i)))))))) =>
                                                             Obj.Sub (pi fun (x : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 i)))))))) (q21 (ieval q24 (ieval q28 (ieval q32 (ieval q36
                                                             (ieval q41 i)))))))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 i)))))))))) q13 q7 (fun i => instLawElInternalSpaceDyn (q16
                                                             (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 i)))))))) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => have e := Hom.eval fun x => q4 (ieval q10 (ieval q15
                                                             (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 (ieval q41 i)))))))); (Sub.meet fun p => if len p = q42 i then Hom.preimage (e p) (q37 (ieval q41 i) (target (q33 (ieval q36
                                                             (ieval q41 i))) p i_1)) else ⊤) ⊓ Sub.meet fun p => if len p < q42 i then Hom.ker ((Hom.sum fun j => e (snoc p j lft)) - e p) ⊓ Sub.meet fun j => Hom.ker (e (snoc p j lft) - e
                                                             (snoc p j rgt)) else ⊤) q535 :) :); (@plot_fun q35 (fun i => NSA.Obj.El (fixed ℕ)) (fun (i : NSA.Obj.El q35.obj) (x : NSA.Obj.El (fixed ℕ)) => NSA.Obj.El (q16 (ieval q20
                                                             (ieval q24 (ieval q28 (ieval q32 (ieval q36 i)))))) → Obj.Sub (pi fun (x : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 i))))))) (q21
                                                             (ieval q24 (ieval q28 (ieval q32 (ieval q36 i))))))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 (ieval q36 i))))))))) q13 q39 (fun i =>
                                                             instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i t i_1 => have e := Hom.eval fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32
                                                             (ieval q36 i))))))); (Sub.meet fun p => if len p = t then Hom.preimage (e p) (q37 i (target (q33 (ieval q36 i)) p i_1)) else ⊤) ⊓ Sub.meet fun p => if len p < t then Hom.ker
                                                             ((Hom.sum fun j => e (snoc p j lft)) - e p) ⊓ Sub.meet fun j => Hom.ker (e (snoc p j lft) - e (snoc p j rgt)) else ⊤) q537 :) :); (@plot_fun q31 (fun i => NSA.Obj.El (q16
                                                             (ieval q20 (ieval q24 (ieval q28 (ieval q32 i))))) → Obj.Sub (q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 i)))))))) (fun (i : NSA.Obj.El q31.obj)
                                                             (x : NSA.Obj.El (q16 (ieval q20 (ieval q24 (ieval q28 (ieval q32 i))))) → Obj.Sub (q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 i)))))))) => NSA.Obj.El
                                                             (fixed ℕ) → NSA.Obj.El (q16 (ieval q20 (ieval q24 (ieval q28 (ieval q32 i))))) → Obj.Sub (pi fun (x : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28
                                                             (ieval q32 i)))))) (q21 (ieval q24 (ieval q28 (ieval q32 i)))))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 i)))))))) q39 q540 (fun i =>
                                                             instLawForallHom) (fun i x => instLawForallHom) (fun i X t i_1 => have e := Hom.eval fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 (ieval q32 i))))));
                                                             (Sub.meet fun p => if len p = t then Hom.preimage (e p) (X (target (q33 i) p i_1)) else ⊤) ⊓ Sub.meet fun p => if len p < t then Hom.ker ((Hom.sum fun j => e
                                                             (snoc p j lft)) - e p) ⊓ Sub.meet fun j => Hom.ker (e (snoc p j lft) - e (snoc p j rgt)) else ⊤) q539 :) :); (@plot_fun q27 (fun i => NSA.Obj.El (Rule (q16 (ieval q20 (ieval q24
                                                             (ieval q28 i)))) (q21 (ieval q24 (ieval q28 i))))) (fun (i : NSA.Obj.El q27.obj) (x : NSA.Obj.El (Rule (q16 (ieval q20 (ieval q24 (ieval q28 i)))) (q21 (ieval q24
                                                             (ieval q28 i))))) => (NSA.Obj.El (q16 (ieval q20 (ieval q24 (ieval q28 i)))) → Obj.Sub (q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 i))))))) → NSA.Obj.El
                                                             (fixed ℕ) → NSA.Obj.El (q16 (ieval q20 (ieval q24 (ieval q28 i)))) → Obj.Sub (pi fun (x : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 (ieval q28 i))))) (q21 (ieval q24
                                                             (ieval q28 i))))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 (ieval q28 i))))))) q13 q543 (fun i => instLawElInternalSpaceDyn (Rule (q16 (ieval q20 (ieval q24
                                                             (ieval q28 i)))) (q21 (ieval q24 (ieval q28 i))))) (fun i x => instLawForallHom) (fun i r X t i_1 => have e := Hom.eval fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24
                                                             (ieval q28 i))))); (Sub.meet fun p => if len p = t then Hom.preimage (e p) (X (target r p i_1)) else ⊤) ⊓ Sub.meet fun p => if len p < t then Hom.ker ((Hom.sum fun j => e
                                                             (snoc p j lft)) - e p) ⊓ Sub.meet fun j => Hom.ker (e (snoc p j lft) - e (snoc p j rgt)) else ⊤) q542 :) :); (@plot_fun q23 (fun i => Scale.Small G (q21 (ieval q24 i))) (fun
                                                             (i : NSA.Obj.El q23.obj) (x : Scale.Small G (q21 (ieval q24 i))) => NSA.Obj.El (Rule (q16 (ieval q20 (ieval q24 i))) (q21 (ieval q24 i))) → (NSA.Obj.El (q16 (ieval q20
                                                             (ieval q24 i))) → Obj.Sub (q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 i)))))) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El (q16 (ieval q20 (ieval q24 i))) → Obj.Sub (pi fun
                                                             (x : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 (ieval q24 i)))) (q21 (ieval q24 i)))) => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 i)))))) (trivialSpace Unit) q546
                                                             (fun i => instLawTrivialSpaceUnit (Scale.Small G (q21 (ieval q24 i)))) (fun i x => instLawForallHom) (fun i [Scale.Small G (q21 (ieval q24 i))] r X t i_1 =>
                                                             have e := Hom.eval fun x => q4 (ieval q10 (ieval q15 (ieval q20 (ieval q24 i)))); (Sub.meet fun p => if len p = t then Hom.preimage (e p) (X (target r p i_1)) else ⊤) ⊓ Sub.meet
                                                             fun p => if len p < t then Hom.ker ((Hom.sum fun j => e (snoc p j lft)) - e p) ⊓ Sub.meet fun j => Hom.ker (e (snoc p j lft) - e (snoc p j rgt)) else ⊤) q545 :) :); (@plot_fun q19
                                                             (fun i => Scale.Small G (Path (q11 (ieval q15 (ieval q20 i))) (q21 i))) (fun (i : NSA.Obj.El q19.obj) (x : Scale.Small G (Path (q11 (ieval q15 (ieval q20 i))) (q21 i))) =>
                                                             [Scale.Small G (q21 i)] → NSA.Obj.El (Rule (q16 (ieval q20 i)) (q21 i)) → (NSA.Obj.El (q16 (ieval q20 i)) → Obj.Sub (q4 (ieval q10 (ieval q15 (ieval q20 i))))) → NSA.Obj.El
                                                             (fixed ℕ) → NSA.Obj.El (q16 (ieval q20 i)) → Obj.Sub (pi fun (x : NSA.Obj.El (Path (q11 (ieval q15 (ieval q20 i))) (q21 i))) => q4 (ieval q10 (ieval q15 (ieval q20 i)))))
                                                             (trivialSpace Unit) q549 (fun i => instLawTrivialSpaceUnit (Scale.Small G (Path (q11 (ieval q15 (ieval q20 i))) (q21 i)))) (fun i x => instLawForallHom) (fun i [Scale.Small G
                                                             (Path (q11 (ieval q15 (ieval q20 i))) (q21 i))] [Scale.Small G (q21 i)] r X t i_1 => have e := Hom.eval fun x => q4 (ieval q10 (ieval q15 (ieval q20 i))); (Sub.meet fun p =>
                                                             if len p = t then Hom.preimage (e p) (X (target r p i_1)) else ⊤) ⊓ Sub.meet fun p => if len p < t then Hom.ker ((Hom.sum fun j => e (snoc p j lft)) - e p) ⊓ Sub.meet fun j =>
                                                             Hom.ker (e (snoc p j lft) - e (snoc p j rgt)) else ⊤) q548 :) :); (@plot_fun q14 (fun i => Obj) (fun (i : NSA.Obj.El q14.obj) (x : Obj) => [inst : Scale.Small G (Path (q11
                                                             (ieval q15 i)) x)] → [Scale.Small G x] → NSA.Obj.El (Rule (q16 i) x) → (NSA.Obj.El (q16 i) → Obj.Sub (q4 (ieval q10 (ieval q15 i)))) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El
                                                             (q16 i) → Obj.Sub (pi fun (x : NSA.Obj.El (Path (q11 (ieval q15 i)) x)) => q4 (ieval q10 (ieval q15 i)))) q6 q552 (fun i => instLawElInternalSpaceDyn q18) (fun i x =>
                                                             instLawForallHom) (fun i {J} [Scale.Small G (Path (q11 (ieval q15 i)) J)] [Scale.Small G J] r X t i_1 => have e := Hom.eval fun x => q4 (ieval q10 (ieval q15 i)); (Sub.meet
                                                             fun p => if len p = t then Hom.preimage (e p) (X (target r p i_1)) else ⊤) ⊓ Sub.meet fun p => if len p < t then Hom.ker ((Hom.sum fun j => e (snoc p j lft)) - e p) ⊓ Sub.meet
                                                             fun j => Hom.ker (e (snoc p j lft) - e (snoc p j rgt)) else ⊤) q551 :) :); (@plot_fun q9 (fun i => Obj) (fun (i : NSA.Obj.El q9.obj) (x : Obj) => {J : Obj} → [inst : Scale.Small G
                                                             (Path (q11 i) J)] → [Scale.Small G J] → NSA.Obj.El (Rule x J) → (NSA.Obj.El x → Obj.Sub (q4 (ieval q10 i))) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El x → Obj.Sub (pi fun (x : NSA.Obj.El
                                                             (Path (q11 i) J)) => q4 (ieval q10 i))) q6 q555 (fun i => instLawElInternalSpaceDyn q18) (fun i x => instLawForallHom) (fun i {I J} [Scale.Small G (Path
                                                             (q11 i) J)] [Scale.Small G J] r X t i_1 => have e := Hom.eval fun x => q4 (ieval q10 i); (Sub.meet fun p => if len p = t then Hom.preimage (e p) (X
                                                             (target r p i_1)) else ⊤) ⊓ Sub.meet fun p => if len p < t then Hom.ker ((Hom.sum fun j => e (snoc p j lft)) - e p) ⊓ Sub.meet fun j => Hom.ker (e (snoc p j lft) - e
                                                             (snoc p j rgt)) else ⊤) q554 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℕ)) (fun (i : NSA.Obj.El q2.obj) (x : NSA.Obj.El (fixed ℕ)) => {I J : Obj} → [inst : Scale.Small G
                                                             (Path x J)] → [Scale.Small G J] → NSA.Obj.El (Rule I J) → (NSA.Obj.El I → Obj.Sub (q4 i)) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El I → Obj.Sub (pi fun (x : NSA.Obj.El (Path x J)) =>
                                                             q4 i)) q13 q558 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i n {I J} [Scale.Small G (Path n J)] [Scale.Small G J] r X t i_1 =>
                                                             have e := Hom.eval fun x => q4 i; (Sub.meet fun p => if len p = t then Hom.preimage (e p) (X (target r p i_1)) else ⊤) ⊓ Sub.meet fun p => if len p < t then Hom.ker ((Hom.sum
                                                             fun j => e (snoc p j lft)) - e p) ⊓ Sub.meet fun j => Hom.ker (e (snoc p j lft) - e (snoc p j rgt)) else ⊤) q557 :) :);
                                                             (@plot_fun q1 (fun i => HX.Obj C) (fun (i : NSA.Obj.El q1.obj) (x : HX.Obj C) => (n : NSA.Obj.El (fixed ℕ)) → {I J : Obj} → [inst : Scale.Small G
                                                                (Path n J)] → [Scale.Small G J] → NSA.Obj.El (Rule I J) → (NSA.Obj.El I → Obj.Sub x) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El I → Obj.Sub (pi fun (x_1 : NSA.Obj.El (Path n J)) =>
                                                                x)) q8 (Space.hom q13 q558) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} n {I J} [Scale.Small G
                                                                (Path n J)] [Scale.Small G J] r X t i_1 => have e := Hom.eval fun x => V; (Sub.meet fun p => if len p = t then Hom.preimage (e p) (X (target r p i_1)) else ⊤) ⊓ Sub.meet
                                                                fun p => if len p < t then Hom.ker ((Hom.sum fun j => e (snoc p j lft)) - e p) ⊓ Sub.meet fun j => Hom.ker (e (snoc p j lft) - e (snoc p j rgt)) else ⊤) q560 :))
set_option maxRecDepth 100000 in
theorem legal_game : Legal (@game G kx C) := by unfold game; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q6 := internalSpace Dyn
                                                                       let q7 := Space.prod q6 (Space.prod C.zoneSpace C.zoneSpace)
                                                                       let q12 := internalSpace Dyn
                                                                       let q37 := Space.hom q12 C.zoneSpace
                                                                       let q57 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
                                                                       let q122 := Space.hom q12 q37
                                                                       let q125 := Space.hom q37 q122
                                                                       let q128 := Space.hom q12 q125
                                                                       let q131 := Space.hom (trivialSpace Unit) q128
                                                                       let q134 := Space.hom (trivialSpace Unit) q131
                                                                       let q137 := Space.hom q6 q134
                                                                       let q140 := Space.hom q6 q137
                                                                       exact fun (q1 : Probe) => have q142 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q139 := (fun
                                                                         (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El (fixed ℕ)) (q11 : Plot q10) => have q136 := (fun (q13 : Probe)
                                                                         (q14 : NSA.Obj.El (Arr q13.obj q8.obj)) (q15 : NSA.Obj.El.{3} (Probe.obj q13) → Obj.{0}) (q16 : Plot q15) => have q133 := (fun (q17 : Probe) (q18 : NSA.Obj.El
                                                                         (Arr q17.obj q13.obj)) (q19 : NSA.Obj.El.{3} (Probe.obj q17) → Obj.{0}) (q20 : Plot q19) => have q130 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q17.obj))
                                                                         (q23 : ∀ (j : NSA.Obj.El q21.obj), Scale.Small G (Path (q10 (ieval q14 (ieval q18 (ieval q22 j)))) (q19 (ieval q22 j)))) (q24 : Plot q23) => have q127 := (fun
                                                                         (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q21.obj)) (q27 : ∀ (j : NSA.Obj.El q25.obj), Scale.Small G (q19 (ieval q22 (ieval q26 j)))) (q28 : Plot q27) =>
                                                                         have q124 := (fun (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q25.obj)) (q31 : (j : NSA.Obj.El q29.obj) → NSA.Obj.El (Rule (q15 (ieval q18 (ieval q22 (ieval q26
                                                                         (ieval q30 j))))) (q19 (ieval q22 (ieval q26 (ieval q30 j)))))) (q32 : Plot q31) => have q121 := (fun (q33 : Probe) (q34 : NSA.Obj.El (Arr q33.obj q29.obj))
                                                                         (q35 : (j : NSA.Obj.El q33.obj) → NSA.Obj.El (q15 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 j)))))) → Obj.Sub (q4 (ieval q9 (ieval q14 (ieval q18
                                                                         (ieval q22 (ieval q26 (ieval q30 (ieval q34 j))))))))) (q36 : Plot q35) => have q119 := (fun (q38 : Probe) (q39 : NSA.Obj.El (Arr q38.obj q33.obj))
                                                                         (q40 : NSA.Obj.El q38.obj → NSA.Obj.El (fixed ℕ)) (q41 : Plot q40) =>
                                                                         have q117 : (∀ (q42 : Probe) (q43 : NSA.Obj.El (Arr q42.obj q38.obj)) (q44 : (j : NSA.Obj.El q42.obj) → NSA.Obj.El (q15 (ieval q18 (ieval q22 (ieval q26 (ieval q30
                                                                           (ieval q34 (ieval q39 (ieval q43 j))))))))), Plot q44 → Plot fun i => Hom.image (Hom.eval (fun i_1 => q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 (ieval q26
                                                                           (ieval q30 (ieval q34 (ieval q39 (ieval q43 i)))))))))) nil) (rel (q10 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39
                                                                           (ieval q43 i))))))))) (q31 (ieval q34 (ieval q39 (ieval q43 i)))) (q35 (ieval q39 (ieval q43 i))) (q40 (ieval q43 i)) (q44 i))) := (fun (q42 : Probe)
                                                                         (q43 : NSA.Obj.El (Arr q42.obj q38.obj)) (q44 : (j : NSA.Obj.El q42.obj) → NSA.Obj.El (q15 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39
                                                                         (ieval q43 j))))))))) (q45 : Plot q44) => have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q42 :); have q47 := (Plot.app
                                                                         (@legal_ieval_const q42.obj q38.obj q43 q42) (plot_id q42) :); have q48 := (Plot.app (@legal_ieval_const q38.obj q33.obj q39 q42) q47 :); have q49 := (Plot.app
                                                                         (@legal_ieval_const q33.obj q29.obj q34 q42) q48 :); have q50 := (Plot.app (@legal_ieval_const q29.obj q25.obj q30 q42) q49 :); have q51 := (Plot.app
                                                                         (@legal_ieval_const q25.obj q21.obj q26 q42) q50 :); have q52 := (Plot.app (@legal_ieval_const q21.obj q17.obj q22 q42) q51 :); have q53 := (Transfer.Prog.plot_push _
                                                                         (fun ρ => Type) q46 (Plot.app (Plot.asLegal q20 q42) q52) :); have q54 := (Plot.app (@legal_ieval_const q17.obj q13.obj q18 q42) q52 :); have q55 := (Plot.app
                                                                         (@legal_ieval_const q13.obj q8.obj q14 q42) q54 :); have q56 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q53 (Plot.app (Plot.asLegal q11 q42) q55) :);
                                                                         let q58 := (fun i => Path (q10 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 (ieval q43 i))))))))) (q19 (ieval q22 (ieval q26 (ieval q30
                                                                         (ieval q34 (ieval q39 (ieval q43 i))))))) :); have q59 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_pi G kx C q42) q58 (Transfer.Prog.plot_readType _ q57 q56) :);
                                                                         have q62 := (fun (q60 : NSA.Obj.El q42.obj) => q23 (ieval q26 (ieval q30 (ieval q34 (ieval q39 (ieval q43 q60))))) :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ q59 q62
                                                                         (@plot_proof q42 _ q62) :); have q78 := (fun (q64 : Probe) (q65 : NSA.Obj.El (Arr q64.obj q42.obj)) (q66 : (j : NSA.Obj.El q64.obj) → NSA.Obj.El (Path (q10 (ieval q14
                                                                         (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 (ieval q43 (ieval q65 j)))))))))) (q19 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39
                                                                         (ieval q43 (ieval q65 j)))))))))) (q67 : Plot q66) => have q68 := (Plot.app (@legal_ieval_const q64.obj q42.obj q65 q64) (plot_id q64) :); have q69 := (Plot.app
                                                                         (@legal_ieval_const q42.obj q38.obj q43 q64) q68 :); have q70 := (Plot.app (@legal_ieval_const q38.obj q33.obj q39 q64) q69 :); have q71 := (Plot.app
                                                                         (@legal_ieval_const q33.obj q29.obj q34 q64) q70 :); have q72 := (Plot.app (@legal_ieval_const q29.obj q25.obj q30 q64) q71 :); have q73 := (Plot.app
                                                                         (@legal_ieval_const q25.obj q21.obj q26 q64) q72 :); have q74 := (Plot.app (@legal_ieval_const q21.obj q17.obj q22 q64) q73 :); have q75 := (Plot.app
                                                                         (@legal_ieval_const q17.obj q13.obj q18 q64) q74 :); have q76 := (Plot.app (@legal_ieval_const q13.obj q8.obj q14 q64) q75 :); have q77 := (Plot.app
                                                                         (@legal_ieval_const q8.obj q2.obj q9 q64) q76 :); (Plot.app (Plot.asLegal q5 q64) q77 :) :); have q79 := (@plot_fun q42 (fun i => NSA.Obj.El (Path (q10 (ieval q14
                                                                         (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 (ieval q43 i))))))))) (q19 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39
                                                                         (ieval q43 i))))))))) (fun i x => HX.Obj C) q12 q7 (fun i => instLawElInternalSpaceDyn (Path (q10 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34
                                                                         (ieval q39 (ieval q43 i))))))))) (q19 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 (ieval q43 i))))))))) (fun i x => instLawProdInternalSpaceDynZoneSpace)
                                                                         (fun i i_1 => q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 (ieval q43 i)))))))))) q78 :); have q80 := (Plot.app
                                                                         (@Hom.legal_image G kx C q42) (Plot.app q63 q79) :); have q81 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q42) q55 :); have q82 := (Plot.app q80 (Plot.app
                                                                         (Plot.asLegal q5 q42) q81) :); have q83 := (@Plot.app _ _ _ _ _ _ _ _ (@Hom.legal_eval G kx C q42) q58 (Transfer.Prog.plot_readType _ q57 q56) :);
                                                                         have q84 := (@Plot.app _ _ _ _ _ _ _ _ q83 q62 (@plot_proof q42 _ q62) :);
                                                                         have q103 : (∀ (q85 : NSA.Obj.El q42.obj), Transfer.Prog.Fits ((_ : (_ : Unit) × Type) × ℕ) q57 (fun ρ => ⟨[], nil._proof_1 ρ⟩) (Transfer.Prog.push
                                                                           ((_ : Unit) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push Unit (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (q19 (ieval q22 (ieval q26
                                                                           (ieval q30 (ieval q34 (ieval q39 (ieval q43 q85)))))))) (q10 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 (ieval q43 q85))))))))))
                                                                           (Path (q10 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 (ieval q43 q85))))))))) (q19 (ieval q22 (ieval q26 (ieval q30 (ieval q34
                                                                           (ieval q39 (ieval q43 q85))))))))) := (fun (q85 : NSA.Obj.El q42.obj) => let q89 := (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 (ieval q43 q85))))) :);
                                                                         let q90 := (q19 q89 :); let q93 := (q10 (ieval q14 (ieval q18 q89)) :); have q102 := (fun (q86 : ShelfModel.Stage) => have q100 := (fun
                                                                         (q87 : ShelfModel.Sample → Type) (q88 : Rep q86 q90 q87) => have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q90 _ q87
                                                                         (@Transfer.Prog.models_empty q86) q88 :); have q98 := (fun (q91 : ShelfModel.Sample → ℕ) (q92 : Rep q86 q93 q91) => have q94 := (Transfer.Prog.rep_readType _ q57 _ _
                                                                         (@Transfer.Prog.models_push q86 _ _ _ _ q93 _ q91 (@Transfer.Prog.models_push q86 (PUnit.{1}) _ _ _ q90 _ q87 (@Transfer.Prog.models_empty q86) q88) q92) :);
                                                                         have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q93 _ q91 q95 q92 :); have q97 := (Transfer.Prog.fits _ _ (fun ρ => ⟨[], nil._proof_1 ρ⟩) _
                                                                         (Path q93 q90) _ q96 q94 :); (Transfer.doneBase q86 _ q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86 Type ℕ) q98 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86 (Type 1) Type) q100 :) :); (Transfer.doneClose _ _ q102 :) :); have q104 := (@Plot.app _ _ _ _ _ _ _ _
                                                                         (Plot.app q84 q79) (fun i => nil) (@Transfer.Prog.plot_read _ _ _ _ _ _ q103 q56) :); have q105 := (Plot.app (@legal_rel G kx C q42) (Plot.app
                                                                         (Plot.asLegal q5 q42) q81) :); have q106 := (Plot.app q105 (Plot.app (Plot.asLegal q11 q42) q55) :); have q107 := (Plot.app q106 (Plot.app
                                                                         (Plot.asLegal q16 q42) q54) :); have q108 := (Plot.app q107 (Plot.app (Plot.asLegal q20 q42) q52) :); have q109 := (@Plot.app _ _ _ _ _ _ _ _ q108 q62
                                                                         (@plot_proof q42 _ q62) :); have q112 := (fun (q110 : NSA.Obj.El q42.obj) => q27 (ieval q30 (ieval q34 (ieval q39 (ieval q43 q110)))) :);
                                                                         have q113 := (@Plot.app _ _ _ _ _ _ _ _ q109 q112 (@plot_proof q42 _ q112) :); have q114 := (Plot.app q113 (Plot.app (Plot.asLegal q32 q42) q49) :);
                                                                         have q115 := (Plot.app q114 (Plot.app (Plot.asLegal q36 q42) q48) :); have q116 := (Plot.app q115 (Plot.app (Plot.asLegal q41 q42) q47) :); (Plot.app
                                                                         (Plot.app q82 q104) (Plot.app q116 q45) :) :); (@plot_fun q38 (fun i => NSA.Obj.El (q15 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 i))))))))
                                                                         (fun i x => Obj.Sub (q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 i)))))))))) q12 C.zoneSpace (fun i =>
                                                                         instLawElInternalSpaceDyn (q15 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 i)))))))) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => Hom.image
                                                                         (Hom.eval (fun x => q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 i))))))))) nil) (rel (q10 (ieval q14 (ieval q18
                                                                         (ieval q22 (ieval q26 (ieval q30 (ieval q34 (ieval q39 i)))))))) (q31 (ieval q34 (ieval q39 i))) (q35 (ieval q39 i)) (q40 i) i_1)) q117 :) :); (@plot_fun q33 (fun i =>
                                                                         NSA.Obj.El (fixed ℕ)) (fun i x => NSA.Obj.El (q15 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 i)))))) → Obj.Sub (q4 (ieval q9 (ieval q14 (ieval q18
                                                                         (ieval q22 (ieval q26 (ieval q30 (ieval q34 i))))))))) q12 q37 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i t i_1 => Hom.image
                                                                         (Hom.eval (fun x => q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 (ieval q34 i)))))))) nil) (rel (q10 (ieval q14 (ieval q18 (ieval q22 (ieval q26
                                                                         (ieval q30 (ieval q34 i))))))) (q31 (ieval q34 i)) (q35 i) t i_1)) q119 :) :); (@plot_fun q29 (fun i => NSA.Obj.El (q15 (ieval q18 (ieval q22 (ieval q26
                                                                         (ieval q30 i))))) → Obj.Sub (q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 i)))))))) (fun i x => NSA.Obj.El (fixed ℕ) → NSA.Obj.El (q15
                                                                         (ieval q18 (ieval q22 (ieval q26 (ieval q30 i))))) → Obj.Sub (q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 i)))))))) q37 q122 (fun i =>
                                                                         instLawForallHom) (fun i x => instLawForallHom) (fun i X t i_1 => Hom.image (Hom.eval (fun x => q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 (ieval q26
                                                                         (ieval q30 i))))))) nil) (rel (q10 (ieval q14 (ieval q18 (ieval q22 (ieval q26 (ieval q30 i)))))) (q31 i) X t i_1)) q121 :) :); (@plot_fun q25 (fun i => NSA.Obj.El
                                                                         (Rule (q15 (ieval q18 (ieval q22 (ieval q26 i)))) (q19 (ieval q22 (ieval q26 i))))) (fun i x => (NSA.Obj.El (q15 (ieval q18 (ieval q22 (ieval q26 i)))) → Obj.Sub (q4
                                                                         (ieval q9 (ieval q14 (ieval q18 (ieval q22 (ieval q26 i))))))) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El (q15 (ieval q18 (ieval q22 (ieval q26 i)))) → Obj.Sub (q4 (ieval q9
                                                                         (ieval q14 (ieval q18 (ieval q22 (ieval q26 i))))))) q12 q125 (fun i => instLawElInternalSpaceDyn (Rule (q15 (ieval q18 (ieval q22 (ieval q26 i)))) (q19 (ieval q22
                                                                         (ieval q26 i))))) (fun i x => instLawForallHom) (fun i r X t i_1 => Hom.image (Hom.eval (fun x => q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 (ieval q26 i)))))) nil)
                                                                         (rel (q10 (ieval q14 (ieval q18 (ieval q22 (ieval q26 i))))) r X t i_1)) q124 :) :); (@plot_fun q21 (fun i => Scale.Small G (q19 (ieval q22 i))) (fun i x => NSA.Obj.El
                                                                         (Rule (q15 (ieval q18 (ieval q22 i))) (q19 (ieval q22 i))) → (NSA.Obj.El (q15 (ieval q18 (ieval q22 i))) → Obj.Sub (q4 (ieval q9 (ieval q14 (ieval q18
                                                                         (ieval q22 i)))))) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El (q15 (ieval q18 (ieval q22 i))) → Obj.Sub (q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 i))))))
                                                                         (trivialSpace Unit) q128 (fun i => instLawTrivialSpaceUnit (Scale.Small G (q19 (ieval q22 i)))) (fun i x => instLawForallHom) (fun i [Scale.Small G (q19
                                                                         (ieval q22 i))] r X t i_1 => Hom.image (Hom.eval (fun x => q4 (ieval q9 (ieval q14 (ieval q18 (ieval q22 i))))) nil) (rel (q10 (ieval q14 (ieval q18
                                                                         (ieval q22 i)))) r X t i_1)) q127 :) :); (@plot_fun q17 (fun i => Scale.Small G (Path (q10 (ieval q14 (ieval q18 i))) (q19 i))) (fun i x => [Scale.Small G
                                                                         (q19 i)] → NSA.Obj.El (Rule (q15 (ieval q18 i)) (q19 i)) → (NSA.Obj.El (q15 (ieval q18 i)) → Obj.Sub (q4 (ieval q9 (ieval q14 (ieval q18 i))))) → NSA.Obj.El
                                                                         (fixed ℕ) → NSA.Obj.El (q15 (ieval q18 i)) → Obj.Sub (q4 (ieval q9 (ieval q14 (ieval q18 i))))) (trivialSpace Unit) q131 (fun i => instLawTrivialSpaceUnit
                                                                         (Scale.Small G (Path (q10 (ieval q14 (ieval q18 i))) (q19 i)))) (fun i x => instLawForallHom) (fun i [Scale.Small G (Path (q10 (ieval q14 (ieval q18 i)))
                                                                         (q19 i))] [Scale.Small G (q19 i)] r X t i_1 => Hom.image (Hom.eval (fun x => q4 (ieval q9 (ieval q14 (ieval q18 i)))) nil) (rel (q10 (ieval q14
                                                                         (ieval q18 i))) r X t i_1)) q130 :) :); (@plot_fun q13 (fun i => Obj) (fun i x => [Scale.Small G (Path (q10 (ieval q14 i)) x)] → [Scale.Small G x] → NSA.Obj.El (Rule
                                                                         (q15 i) x) → (NSA.Obj.El (q15 i) → Obj.Sub (q4 (ieval q9 (ieval q14 i)))) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El (q15 i) → Obj.Sub (q4 (ieval q9 (ieval q14 i)))) q6 q134
                                                                         (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i {J} [Scale.Small G (Path (q10
                                                                         (ieval q14 i)) J)] [Scale.Small G J] r X t i_1 => Hom.image (Hom.eval (fun x => q4 (ieval q9 (ieval q14 i))) nil) (rel (q10 (ieval q14 i)) r X t i_1)) q133 :) :);
                                                                         (@plot_fun q8 (fun i => Obj) (fun i x => {J : Obj} → [Scale.Small G (Path (q10 i) J)] → [Scale.Small G J] → NSA.Obj.El (Rule x J) → (NSA.Obj.El x → Obj.Sub (q4
                                                                         (ieval q9 i))) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El x → Obj.Sub (q4 (ieval q9 i))) q6 q137 (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x =>
                                                                         instLawForallHom) (fun i {I J} [Scale.Small G (Path (q10 i) J)] [Scale.Small G J] r X t i_1 => Hom.image (Hom.eval (fun x => q4 (ieval q9 i)) nil) (rel
                                                                         (q10 i) r X t i_1)) q136 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => {I J : Obj} → [Scale.Small G (Path x J)] → [Scale.Small G J] → NSA.Obj.El
                                                                         (Rule I J) → (NSA.Obj.El I → Obj.Sub (q4 i)) → NSA.Obj.El (fixed ℕ) → NSA.Obj.El I → Obj.Sub (q4 i)) q12 q140 (fun i => instLawElInternalSpaceDyn (fixed ℕ))
                                                                         (fun i x => instLawForallHom) (fun i n {I J} [Scale.Small G (Path n J)] [Scale.Small G J] r X t i_1 => Hom.image (Hom.eval (fun x => q4 i) nil)
                                                                         (rel n r X t i_1)) q139 :) :); (@plot_fun q1 (fun i => HX.Obj C) (fun i x => (n : NSA.Obj.El (fixed ℕ)) → {I J : Obj} → [Scale.Small G
                                                                                                           (Path n J)] → [Scale.Small G J] → NSA.Obj.El (Rule I J) → (NSA.Obj.El I → Obj.Sub x) → NSA.Obj.El
                                                                                                           (fixed ℕ) → NSA.Obj.El I → Obj.Sub x) q7 (Space.hom q12 q140) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x =>
                                                                                                           instLawForallHom) (fun i {V} n {I J} [Scale.Small G (Path n J)] [Scale.Small G J] r X t i_1 => Hom.image (Hom.eval (fun x => V) nil)
                                                                                                           (rel n r X t i_1)) q142 :))

structure Win (t : ℕˢ) (i : I) (x : V.El ⊤) (y : Path n J → V.El ⊤) : Prop where
  lic : Legal y
  nil : y nil = x
  leaf (p) : len p = t → y p ∈ₕ X (target r p i)
  sum (p) : len p < t → (∑ₑ j, y (snoc p j lft)) = y p
  fork (p) : len p < t → ∀ j, y (snoc p j lft) = y (snoc p j rgt)

private theorem mem_if (p : Prop) [Decidable p] (x : V.El ⊤) (Y : V.Sub) :
    x ∈ₕ (if p then Y else ⊤) ↔ (p → x ∈ₕ Y) := by by_cases p <;> simp [*]

theorem mem_game (lX : Legal X) {t i} {x : V.El ⊤} :
    x ∈ₕ game n r X t i ↔ ∃ y, Win n r X t i x y := by
  (suffices q0 : (∃ x_1, ((∀ (i_1 : NSA.Obj.El (Path n J)), len i_1 = t → Sub.contains (X (target r i_1 i)) (El.eval x_1 i_1)) ∧ ∀ (i : NSA.Obj.El (Path n J)), len i < t → (El.sum fun i_1 => El.eval x_1
     (snoc i i_1 lft)) = El.eval x_1 i ∧ ∀ (i_1 : NSA.Obj.El J), El.eval x_1 (snoc i i_1 lft) = El.eval x_1 (snoc i i_1 rgt)) ∧ El.eval x_1 nil = x) ↔ ∃ y, Win n r X t i x y from (by
      rename_i qi1 qi2
      set_option backward.isDefEq.respectTransparency false in
      let q1 := Path n J
      let q2 := pi fun (i : NSA.Obj.El q1) => V
      let q3 := fun (p : NSA.Obj.El q1) => if len p = t then Hom.preimage (Hom.eval (fun (x : NSA.Obj.El q1) => V) p) (X (target r p i)) else ⊤
      let q4 := fun (p : NSA.Obj.El q1) => if len p < t then Hom.ker ((Hom.sum fun (j : NSA.Obj.El J) => Hom.eval (fun (x : NSA.Obj.El q1) => V) (snoc p j lft)) - Hom.eval (fun (x : NSA.Obj.El q1) => V) p) ⊓ Sub.meet fun
        (j : NSA.Obj.El J) => Hom.ker (Hom.eval (fun (x : NSA.Obj.El q1) => V) (snoc p j lft) - Hom.eval (fun (x : NSA.Obj.El q1) => V) (snoc p j rgt)) else ⊤
      have q5 := @Hom.mem_image G kx C ⊤ q2 V (Hom.eval (fun x => V) nil) (Sub.meet q3 ⊓ Sub.meet q4) x
      let q13 := internalSpace Dyn
      let q14 := GermKit.U.standard Type
      let q22 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
      have q36 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × ℕ)))
      let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q14 Transfer.Prog.empty J) n
      let q54 := fun (x : NSA.Obj.El q1) => HX.Obj C
      let q55 := C.zoneSpace
      let q56 := Space.prod (internalSpace Dyn) (Space.prod q55 q55)
      let q67 := fixed Bool
      let q93 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2
      let q96 := fun (ρ : (_ : Sigma q93) × ℕ) => { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }
      have q112 := NSA.instAllLegalEl (fixed (Option ((_ : Sigma q93) × ℕ)))
      have q120 := fun (q8 : Probe) => have q118 := (fun (q9 : Probe) (q10 : NSA.Obj.El (Arr q9.obj q8.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El q1) (q12 : Plot q11) => have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl q14)
        (fixed ℕ) q9 :); have q35 := (fun (q16 : NSA.Obj.El q9.obj) => have q34 := (fun (q17 : ShelfModel.Stage) => have q32 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q17 J q18) => have q30 := (fun (q20 : ShelfModel.Sample → ℕ)
        (q21 : Rep q17 n q20) => have q23 := (Transfer.Prog.rep_readType _ q22 _ _ (@Transfer.Prog.models_push q17 _ _ _ _ n _ q20 (@Transfer.Prog.models_push q17 (PUnit.{1}) _ q14 _ J _ q18 (@Transfer.Prog.models_empty q17) q19) q21) :);
        have q29 := (fun (q24 : Reidx q17) (q25 : (i : ShelfModel.Sample) → { l : List (q18 (q24.run i) × Bool) // List.length l ≤ q20 (q24.run i) }) (q26 : Rep q24.stage (q11 q16) q25) => have q27 := (Transfer.Prog.models_push _ q22 q1 _
        (q11 q16) _ q25 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q17 q14 _ J q18 q19 q24)) (@Rep.reidx q17 _ _ n q20 q21 q24)) q26 :);
        have q28 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q27 (@Transfer.tr_std q24.stage Type ℕ) :); (Transfer.doneBase q24.stage _ q28 :) :); (Transfer.discharge _ _ q1 _ _ q23 q29 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 1) Type) q32 :) :); (Transfer.doneClose _ _ q34 :) :);
        have q38 := (Transfer.Prog.plot_push _ q22 (@legal_auto _ _ _ q36 q37 q9) q12 :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q9) q15) (fun i => len (q11 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q38) :);
        have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q9 :); have q41 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q2 q9 :); have q42 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q9 :); have q43 := (Plot.app
        (Plot.app (@Hom.legal_preimage G kx C q9) q41) q42 :); have q44 := (Plot.app (@Hom.legal_eval G kx C q9) (@legal_auto _ _ _ (NSA.instAllLegalEl q14) q1 q9) :); have q46 := (plot_proof (fun (q45 : NSA.Obj.El q9.obj) => qi1) :);
        have q47 := (@Plot.app _ _ _ _ _ _ _ _ q44 (fun (q45 : NSA.Obj.El q9.obj) => qi1) q46 :); have q53 := (fun (q48 : Probe) (q49 : NSA.Obj.El (Arr q48.obj q9.obj)) (q50 : NSA.Obj.El q48.obj → NSA.Obj.El q1) (q51 : Plot q50) =>
        @legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q48 :); have q57 := (@plot_fun q9 (fun i => NSA.Obj.El q1) (fun i => q54) q13 q56 (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x =>
        V) q53 :); have q111 := (fun (q58 : NSA.Obj.El q9.obj) => have q110 := (fun (q59 : ShelfModel.Stage) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q59)
        (@Transfer.tr_std q59 Type ℕ) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q67 _ (fun i => Bool) (@Transfer.Prog.models_empty q59) (@Transfer.tr_std q59 Type Bool) :); have q108 := (fun
        (q60 : ShelfModel.Sample → Type) (q61 : Rep q59 I q60) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ I _ q60 (@Transfer.Prog.models_empty q59) q61 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q14 _ I _ q60 q68 q61 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :); have q106 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q59 J q62) => have q66 := (Transfer.Prog.models_push _
        (fun ρ => Type) q14 _ J _ q62 (@Transfer.Prog.models_empty q59) q63 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Arr q67 I) _ (fun i => Bool → q60 i) q66 q70 :); have q72 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Arr J (Arr q67 I)) _ (fun i => q62 i → Bool → q60 i) q65 q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Arr I (Arr J (Arr q67 I))) _ (fun i => q60 i → q62 i → Bool → q60 i) q64 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q75 :); have q105 := (fun (q77 : Reidx q59) (q78 : (i : ShelfModel.Sample) → ℕ → q60 (q77.run i) → q62 (q77.run i) → Bool → q60 (q77.run i)) (q79 : Rep q77.stage r q78) => have q103 := (fun
        (q80 : ShelfModel.Sample → ℕ) (q81 : Rep q77.stage n q80) => have q82 := (Transfer.Prog.rep_readType _ q22 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ q80 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q59 q14 _ J q62 q63 q77)) q81) :); have q102 := (fun (q83 : Reidx q77.stage)
        (q84 : (i : ShelfModel.Sample) → { l : List ((fun (i : ShelfModel.Sample) => q62 (q77.run i)) (q83.run i) × Bool) // List.length l ≤ q80 (q83.run i) }) (q85 : Rep q83.stage (q11 q58) q84) => have q100 := (fun (q86 : Reidx q83.stage)
        (q87 : (i : ShelfModel.Sample) → (fun i => (fun i => q60 (q77.run i)) (q83.run i)) (q86.run i)) (q88 : Rep q86.stage i q87) => have q89 := (Rep.reidx (Rep.reidx (Rep.reidx q63 q77) q83) q86 :); have q90 := (Rep.reidx (Rep.reidx
        (Rep.reidx q61 q77) q83) q86 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ I _ (fun i => (fun i => (fun i => q60 (q77.run i)) (q83.run i)) (q86.run i)) (@Transfer.Prog.models_empty q86.stage) q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ J _ (fun i => (fun i => (fun i => q62 (q77.run i)) (q83.run i)) (q86.run i)) q91 q89 :); have q94 := (Transfer.Prog.models_push _ q93 (Rule I J) _ r _ (fun i =>
        (fun i => q78 (q83.run i)) (q86.run i)) q92 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q78 q79 q83) q86) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => (fun i => q80 (q83.run i)) (q86.run i)) q94
        (Rep.reidx (Rep.reidx q81 q83) q86) :); have q97 := (Transfer.Prog.models_push _ q96 q1 _ (q11 q58) _ (fun i => q84 (q86.run i)) q95 (@Rep.reidx _ q1 _ _ q84 q85 q86) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.2) I _ i _ q87 q97 q88 :); have q99 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.1.2) (fun ρ => target' ρ.1.1.1.2 ρ.1.2.val ρ.2) _ I _ q98 q90 :); (Transfer.doneBase q86.stage _ q99 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx (Rep.reidx q61 q77) q83) q100 :) :); (Transfer.discharge _ _ q1 _ _ q82 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77.stage Type ℕ) q103 :) :); (Transfer.discharge _ _ (Rule I J) _ _ q76 q105 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q108 :) :); (Transfer.doneClose _ _ q110 :) :);
        have q113 := (@legal_auto _ _ _ q112 (Transfer.Prog.push (Sigma q93) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q93 (Rule I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q14
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q14 Transfer.Prog.empty I) J) r) n) q9 :); have q114 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.1.1.2) (Transfer.Prog.plot_push _ q96 q113 q12) (@legal_auto _ _ _
        (NSA.instAllLegalEl I) i q9) :); have q115 := (@Plot.app _ _ _ _ _ _ _ _ (lX q9) (fun i_1 => target r (q11 i_1) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q111 q114) :); have q116 := (Plot.app (Plot.app q43 (Plot.app
        (Plot.app q47 q57) q12)) q115 :); have q117 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C q2) ⊤ q9 :); (plot_ite (Plot.app q39 q40) q116 q117 :) :);
        (@plot_fun q8 (fun i => NSA.Obj.El q1) (fun i x => Obj.Sub q2) q13 q55 (fun i => instLawElInternalSpaceDyn q1) (fun i x => Sub.instLawZoneSpace) (fun i => q3) q118 :)
      have q121 := @id ((Legal q3)) q120
      let q197 := fun (ρ : Sigma q22) => ρ.1.1.2
      let q201 := fun (ρ : (_ : Sigma q197) × Bool) => { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }
      let q202 := fun (ρ : (_ : Sigma q197) × Bool) => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨ρ.1.1.2.val ++ [(ρ.1.2, ρ.2)], snoc._proof_1 ρ h⟩ else ρ.1.1.2
      have q334 := fun (q129 : Probe) => have q332 := (fun (q130 : Probe) (q131 : NSA.Obj.El (Arr q130.obj q129.obj)) (q132 : NSA.Obj.El q130.obj → NSA.Obj.El q1) (q133 : Plot q132) => have q134 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed (Option Unit))) Transfer.Prog.empty q130 :); have q153 := (fun (q135 : NSA.Obj.El q130.obj) => have q152 := (fun (q136 : ShelfModel.Stage) => have q150 := (fun (q137 : ShelfModel.Sample → Type) (q138 : Rep q136 J q137) =>
        have q148 := (fun (q139 : ShelfModel.Sample → ℕ) (q140 : Rep q136 n q139) => have q141 := (Transfer.Prog.rep_readType _ q22 _ _ (@Transfer.Prog.models_push q136 _ _ _ _ n _ q139 (@Transfer.Prog.models_push q136
        (PUnit.{1}) _ q14 _ J _ q137 (@Transfer.Prog.models_empty q136) q138) q140) :); have q147 := (fun (q142 : Reidx q136) (q143 : (i : ShelfModel.Sample) → { l : List (q137 (q142.run i) × Bool) // List.length l ≤ q139 (q142.run i) })
        (q144 : Rep q142.stage (q132 q135) q143) => have q145 := (Transfer.Prog.models_push _ q22 q1 _ (q132 q135) _ q143 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q136 q14 _ J q137 q138 q142)) (@Rep.reidx q136 _ _ n q139 q140 q142)) q144 :); have q146 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q145
        (@Transfer.tr_std q142.stage Type ℕ) :); (Transfer.doneBase q142.stage _ q146 :) :); (Transfer.discharge _ _ q1 _ _ q141 q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q136 Type ℕ) q148 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q136 (Type 1) Type) q150 :) :); (Transfer.doneClose _ _ q152 :) :); have q154 := (Transfer.Prog.plot_push _ q22 (@legal_auto _ _ _ q36 q37 q130) q133 :);
        have q155 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => len (q132 i)) q134 (@Transfer.Prog.plot_read _ _ _ _ _ _ q153 q154) :); have q156 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q130 :);
        have q157 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q155 q156) :); have q158 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q2 q130 :); have q159 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q130 :); have q160 := (Plot.app (Plot.app (@Hom.legal_ker G kx C q130) q158) q159 :); have q161 := (Plot.app (Plot.app (@Hom.legal_sub G kx C q130) q158) q159 :); have q162 := (@legal_auto _ _ _
        (NSA.instAllLegalEl q14) J q130 :); have q164 := (plot_proof (fun (q163 : NSA.Obj.El q130.obj) => qi2) :); have q165 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Hom.legal_sum G kx C q130) q162) (fun (q163 : NSA.Obj.El q130.obj) =>
        qi2) q164 :); have q220 := (fun (q166 : Probe) (q167 : NSA.Obj.El (Arr q166.obj q130.obj)) (q168 : NSA.Obj.El q166.obj → NSA.Obj.El J) (q169 : Plot q168) => have q170 := (@legal_auto _ _ _ (NSA.instAllLegalEl q14) q1 q166 :);
        have q172 := (plot_proof (fun (q171 : NSA.Obj.El q166.obj) => qi1) :); have q173 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Hom.legal_eval G kx C q166) q170) (fun (q171 : NSA.Obj.El q166.obj) => qi1) q172 :); have q179 := (fun
        (q174 : Probe) (q175 : NSA.Obj.El (Arr q174.obj q166.obj)) (q176 : NSA.Obj.El q174.obj → NSA.Obj.El q1) (q177 : Plot q176) => @legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q174 :); have q180 := (@plot_fun q166 (fun i =>
        NSA.Obj.El q1) (fun i => q54) q13 q56 (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => V) q179 :); have q214 := (fun (q181 : NSA.Obj.El q166.obj) => have q213 := (fun
        (q182 : ShelfModel.Stage) => have q211 := (fun (q183 : ShelfModel.Sample → Type) (q184 : Rep q182 J q183) => have q209 := (fun (q185 : ShelfModel.Sample → ℕ) (q186 : Rep q182 n q185) =>
        have q187 := (Transfer.Prog.rep_readType _ q22 _ _ (@Transfer.Prog.models_push q182 _ _ _ _ n _ q185 (@Transfer.Prog.models_push q182 (PUnit.{1}) _ q14 _ J _ q183 (@Transfer.Prog.models_empty q182) q184) q186) :); have q208 := (fun
        (q188 : Reidx q182) (q189 : (i : ShelfModel.Sample) → { l : List (q183 (q188.run i) × Bool) // List.length l ≤ q185 (q188.run i) }) (q190 : Rep q188.stage (q132 (ieval q167 q181)) q189) => have q206 := (fun (q191 : Reidx q188.stage)
        (q192 : (i : ShelfModel.Sample) → (fun i => q183 (q188.run i)) (q191.run i)) (q193 : Rep q191.stage (q168 q181) q192) => have q196 := (Transfer.Prog.models_push _ q22 q1 _ (q132 (ieval q167 q181)) _ (fun i => q189 (q191.run i))
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q14 _ J _ (Rep.reidx q184 q188) q191)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q182 _ _ n q185 q186 q188) q191)) (@Rep.reidx _ q1 _ _ q189 q190 q191) :); have q198 := (Transfer.Prog.models_push _ q197 J _ (q168 q181) _ q192 q196 q193 :); have q200 := (Transfer.Prog.rep_readType _ q22 _ _
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q14 _ J _ (Rep.reidx q184 q188) q191)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q182 _ _ n q185 q186 q188) q191)) :); have q204 := (fun (q194 : ShelfModel.Sample → Bool) (q195 : Rep q191.stage lft q194) => have q199 := (Transfer.Prog.models_push _ (fun ρ => Bool) q67 _ lft _ q194 q198 q195 :);
        (Transfer.doneBase q191.stage _ (Transfer.Prog.fits _ q201 q202 _ q1 _ q199 q200) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q191.stage Type Bool) q204 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q184 q188) q206 :) :); (Transfer.discharge _ _ q1 _ _ q187 q208 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q182 Type ℕ) q209 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q182
        (Type 1) Type) q211 :) :); (Transfer.doneClose _ _ q213 :) :); have q215 := (Plot.app (@legal_ieval_const q166.obj q130.obj q167 q166) (plot_id q166) :); have q216 := (Transfer.Prog.plot_push _ q22 (@legal_auto _ _ _ q36 q37 q166)
        (Plot.app (Plot.asLegal q133 q166) q215) :); have q217 := (@legal_auto _ _ _ (NSA.instAllLegalEl q67) lft q166 :); have q218 := (Transfer.Prog.plot_push _ (fun ρ => Bool) (Transfer.Prog.plot_push _ q197 q216 q169) q217 :);
        (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q173 q180) (fun i => snoc (q132 (ieval q167 i)) (q168 i) lft) (@Transfer.Prog.plot_read _ _ _ _ _ _ q214 q218) :) :); have q221 := (@plot_fun q130 (fun i => NSA.Obj.El J) (fun i x =>
        Hom q2 V) q13 q55 (fun i => instLawElInternalSpaceDyn J) (fun i x => Hom.instLawZoneSpace) (fun i j => Hom.eval (fun x => V) (snoc (q132 i) j lft)) q220 :); have q222 := (Plot.app (Plot.app (Plot.app q165 q158) q159) q221 :);
        have q223 := (@legal_auto _ _ _ (NSA.instAllLegalEl q14) q1 q130 :); have q225 := (plot_proof (fun (q224 : NSA.Obj.El q130.obj) => qi1) :); have q226 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Hom.legal_eval G kx C q130) q223) (fun
        (q224 : NSA.Obj.El q130.obj) => qi1) q225 :); have q232 := (fun (q227 : Probe) (q228 : NSA.Obj.El (Arr q227.obj q130.obj)) (q229 : NSA.Obj.El q227.obj → NSA.Obj.El q1) (q230 : Plot q229) => @legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q227 :); have q233 := (@plot_fun q130 (fun i => NSA.Obj.El q1) (fun i => q54) q13 q56 (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => V) q232 :);
        have q234 := (Plot.app (Plot.app q161 q222) (Plot.app (Plot.app q226 q233) q133) :); have q235 := (Plot.app (Plot.app (@Sub.legal_inf G kx C q130) q158) (Plot.app q160 q234) :); have q236 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@Sub.legal_meet G kx C q130) q162) (fun (q163 : NSA.Obj.El q130.obj) => qi2) q164 :); have q327 := (fun (q237 : Probe) (q238 : NSA.Obj.El (Arr q237.obj q130.obj)) (q239 : NSA.Obj.El q237.obj → NSA.Obj.El J) (q240 : Plot q239) =>
        have q241 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q2 q237 :); have q242 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q237 :); have q243 := (Plot.app (Plot.app (@Hom.legal_ker G kx C q237) q241) q242 :);
        have q244 := (Plot.app (Plot.app (@Hom.legal_sub G kx C q237) q241) q242 :); have q245 := (@legal_auto _ _ _ (NSA.instAllLegalEl q14) q1 q237 :); have q247 := (plot_proof (fun (q246 : NSA.Obj.El q237.obj) => qi1) :);
        have q248 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Hom.legal_eval G kx C q237) q245) (fun (q246 : NSA.Obj.El q237.obj) => qi1) q247 :); have q254 := (fun (q249 : Probe) (q250 : NSA.Obj.El (Arr q249.obj q237.obj))
        (q251 : NSA.Obj.El q249.obj → NSA.Obj.El q1) (q252 : Plot q251) => @legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q249 :); have q255 := (@plot_fun q237 (fun i => NSA.Obj.El q1) (fun i => q54) q13 q56 (fun i =>
        instLawElInternalSpaceDyn q1) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => V) q254 :); have q286 := (fun (q256 : NSA.Obj.El q237.obj) => have q285 := (fun (q257 : ShelfModel.Stage) => have q283 := (fun
        (q258 : ShelfModel.Sample → Type) (q259 : Rep q257 J q258) => have q281 := (fun (q260 : ShelfModel.Sample → ℕ) (q261 : Rep q257 n q260) => have q262 := (Transfer.Prog.rep_readType _ q22 _ _
        (@Transfer.Prog.models_push q257 _ _ _ _ n _ q260 (@Transfer.Prog.models_push q257 (PUnit.{1}) _ q14 _ J _ q258 (@Transfer.Prog.models_empty q257) q259) q261) :); have q280 := (fun (q263 : Reidx q257)
        (q264 : (i : ShelfModel.Sample) → { l : List (q258 (q263.run i) × Bool) // List.length l ≤ q260 (q263.run i) }) (q265 : Rep q263.stage (q132 (ieval q238 q256)) q264) => have q278 := (fun (q266 : Reidx q263.stage)
        (q267 : (i : ShelfModel.Sample) → (fun i => q258 (q263.run i)) (q266.run i)) (q268 : Rep q266.stage (q239 q256) q267) => have q271 := (Transfer.Prog.models_push _ q22 q1 _ (q132 (ieval q238 q256)) _ (fun i => q264 (q266.run i))
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q14 _ J _ (Rep.reidx q259 q263) q266)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q257 _ _ n q260 q261 q263) q266)) (@Rep.reidx _ q1 _ _ q264 q265 q266) :); have q272 := (Transfer.Prog.models_push _ q197 J _ (q239 q256) _ q267 q271 q268 :); have q274 := (Transfer.Prog.rep_readType _ q22 _ _
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q14 _ J _ (Rep.reidx q259 q263) q266)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q257 _ _ n q260 q261 q263) q266)) :); have q276 := (fun (q269 : ShelfModel.Sample → Bool) (q270 : Rep q266.stage lft q269) => have q273 := (Transfer.Prog.models_push _ (fun ρ => Bool) q67 _ lft _ q269 q272 q270 :);
        (Transfer.doneBase q266.stage _ (Transfer.Prog.fits _ q201 q202 _ q1 _ q273 q274) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q266.stage Type Bool) q276 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q259 q263) q278 :) :); (Transfer.discharge _ _ q1 _ _ q262 q280 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q257 Type ℕ) q281 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q257
        (Type 1) Type) q283 :) :); (Transfer.doneClose _ _ q285 :) :); have q287 := (Plot.app (@legal_ieval_const q237.obj q130.obj q238 q237) (plot_id q237) :); have q288 := (Transfer.Prog.plot_push _ q22 (@legal_auto _ _ _ q36 q37 q237)
        (Plot.app (Plot.asLegal q133 q237) q287) :); have q289 := (@legal_auto _ _ _ (NSA.instAllLegalEl q67) lft q237 :); have q290 := (Transfer.Prog.plot_push _ (fun ρ => Bool) (Transfer.Prog.plot_push _ q197 q288 q240) q289 :);
        have q291 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q248 q255) (fun i => snoc (q132 (ieval q238 i)) (q239 i) lft) (@Transfer.Prog.plot_read _ _ _ _ _ _ q286 q290) :); have q322 := (fun (q292 : NSA.Obj.El q237.obj) => have q321 := (fun
        (q293 : ShelfModel.Stage) => have q319 := (fun (q294 : ShelfModel.Sample → Type) (q295 : Rep q293 J q294) => have q317 := (fun (q296 : ShelfModel.Sample → ℕ) (q297 : Rep q293 n q296) =>
        have q298 := (Transfer.Prog.rep_readType _ q22 _ _ (@Transfer.Prog.models_push q293 _ _ _ _ n _ q296 (@Transfer.Prog.models_push q293 (PUnit.{1}) _ q14 _ J _ q294 (@Transfer.Prog.models_empty q293) q295) q297) :); have q316 := (fun
        (q299 : Reidx q293) (q300 : (i : ShelfModel.Sample) → { l : List (q294 (q299.run i) × Bool) // List.length l ≤ q296 (q299.run i) }) (q301 : Rep q299.stage (q132 (ieval q238 q292)) q300) => have q314 := (fun (q302 : Reidx q299.stage)
        (q303 : (i : ShelfModel.Sample) → (fun i => q294 (q299.run i)) (q302.run i)) (q304 : Rep q302.stage (q239 q292) q303) => have q307 := (Transfer.Prog.models_push _ q22 q1 _ (q132 (ieval q238 q292)) _ (fun i => q300 (q302.run i))
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q14 _ J _ (Rep.reidx q295 q299) q302)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q293 _ _ n q296 q297 q299) q302)) (@Rep.reidx _ q1 _ _ q300 q301 q302) :); have q308 := (Transfer.Prog.models_push _ q197 J _ (q239 q292) _ q303 q307 q304 :); have q310 := (Transfer.Prog.rep_readType _ q22 _ _
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q14 _ J _ (Rep.reidx q295 q299) q302)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q293 _ _ n q296 q297 q299) q302)) :); have q312 := (fun (q305 : ShelfModel.Sample → Bool) (q306 : Rep q302.stage rgt q305) => have q309 := (Transfer.Prog.models_push _ (fun ρ => Bool) q67 _ rgt _ q305 q308 q306 :);
        (Transfer.doneBase q302.stage _ (Transfer.Prog.fits _ q201 q202 _ q1 _ q309 q310) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q302.stage Type Bool) q312 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q295 q299) q314 :) :); (Transfer.discharge _ _ q1 _ _ q298 q316 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q293 Type ℕ) q317 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q293
        (Type 1) Type) q319 :) :); (Transfer.doneClose _ _ q321 :) :); have q323 := (@legal_auto _ _ _ (NSA.instAllLegalEl q67) rgt q237 :); have q324 := (Transfer.Prog.plot_push _ (fun ρ => Bool)
        (Transfer.Prog.plot_push _ q197 q288 q240) q323 :); have q325 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q248 q255) (fun i => snoc (q132 (ieval q238 i)) (q239 i) rgt) (@Transfer.Prog.plot_read _ _ _ _ _ _ q322 q324) :); (Plot.app q243
        (Plot.app (Plot.app q244 q291) q325) :) :); have q328 := (@plot_fun q130 (fun i => NSA.Obj.El J) (fun i x => Obj.Sub q2) q13 q55 (fun i => instLawElInternalSpaceDyn J) (fun i x => Sub.instLawZoneSpace) (fun i j => Hom.ker (Hom.eval
        (fun x => V) (snoc (q132 i) j lft) - Hom.eval (fun x => V) (snoc (q132 i) j rgt))) q327 :); have q329 := (Plot.app q235 (Plot.app (Plot.app q236 q158) q328) :); have q330 := (@legal_auto _ _ _
        (@Sub.instAllLegal G kx C q2) ⊤ q130 :); (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLT (len (q132 i)) t) _ _ q157 q329 q330 :) :);
        (@plot_fun q129 (fun i => NSA.Obj.El q1) (fun i x => Obj.Sub q2) q13 q55 (fun i => instLawElInternalSpaceDyn q1) (fun i x => Sub.instLawZoneSpace) (fun i => q4) q332 :)
      have q335 := @id ((Legal q4)) q334
      have q508 := fun (q6 : El q2 ⊤) => have q7 := (@Sub.mem_inf G kx C ⊤ q2 (Sub.meet q3) (Sub.meet q4) q6 :); have q122 := (propext (@Sub.mem_meet _ _ _ ⊤ _ qi1 _ _ qi1 q6 q121) :); have q127 := (fun (q123 : NSA.Obj.El q1) =>
        have q124 := (@mem_if G kx C q2 (len q123 = t) (LinearOrder.toDecidableEq (len q123) t) q6 (Hom.preimage (Hom.eval (fun x => V) q123) (X (target r q123 i))) :); have q125 := (@Hom.mem_preimage G kx C ⊤ q2 V (Hom.eval (fun x =>
        V) q123) (X (target r q123 i)) q6 :); have q126 := (implies_congr (@Eq.refl Prop (len q123 = t)) (propext q125) :); (Eq.trans (propext q124) q126 :) :); have q128 := (@congrArg _ (Prop → Prop) _
        (∀ (i_1 : NSA.Obj.El q1), len i_1 = t → Sub.contains (X (target r i_1 i)) (El.eval q6 i_1)) And (Eq.trans q122 (forall_congr q127)) :); have q336 := (propext (@Sub.mem_meet _ _ _ ⊤ _ qi1 _ _ qi1 q6 q335) :);
        have q505 : (∀ (q337 : NSA.Obj.El q1), Sub.contains (if len q337 < t then Hom.ker ((Hom.sum fun j => Hom.eval (fun x => V) (snoc q337 j lft)) - Hom.eval (fun x => V) q337) ⊓ Sub.meet fun j => Hom.ker (Hom.eval (fun x => V)
          (snoc q337 j lft) - Hom.eval (fun x => V) (snoc q337 j rgt)) else ⊤) q6 = (len q337 < t → (El.sum fun i => El.eval q6 (snoc q337 i lft)) = El.eval q6 q337 ∧ ∀ (a : NSA.Obj.El J), El.eval q6 (snoc q337 a lft) = El.eval q6
          (snoc q337 a rgt))) := (fun (q337 : NSA.Obj.El q1) => let q338 := (fun j => Hom.ker (Hom.eval (fun x => V) (snoc q337 j lft) - Hom.eval (fun x => V) (snoc q337 j rgt)) :); have q339 := (@mem_if G kx C q2 (len q337 < t)
        (LinearOrder.toDecidableLT (len q337) t) q6 (Hom.ker ((Hom.sum fun j => Hom.eval (fun x => V) (snoc q337 j lft)) - Hom.eval (fun x => V) q337) ⊓ Sub.meet q338) :); have q340 := (@Sub.mem_inf G kx C ⊤ q2 (Hom.ker ((Hom.sum fun j =>
        Hom.eval (fun x => V) (snoc q337 j lft)) - Hom.eval (fun x => V) q337)) (Sub.meet q338) q6 :); have q341 := (@Hom.mem_ker G kx C ⊤ q2 V ((Hom.sum fun j => Hom.eval (fun x => V) (snoc q337 j lft)) - Hom.eval (fun x => V) q337) q6 :);
        let q389 := (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) q22 q1 q37 q337 :); have q396 := (fun (q342 : Probe) => have q394 := (fun (q343 : Probe) (q344 : NSA.Obj.El (Arr q343.obj q342.obj))
        (q345 : NSA.Obj.El q343.obj → NSA.Obj.El J) (q346 : Plot q345) => have q347 := (@legal_auto _ _ _ (NSA.instAllLegalEl q14) q1 q343 :); have q349 := (plot_proof (fun (q348 : NSA.Obj.El q343.obj) => qi1) :);
        have q350 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Hom.legal_eval G kx C q343) q347) (fun (q348 : NSA.Obj.El q343.obj) => qi1) q349 :); have q356 := (fun (q351 : Probe) (q352 : NSA.Obj.El (Arr q351.obj q343.obj))
        (q353 : NSA.Obj.El q351.obj → NSA.Obj.El q1) (q354 : Plot q353) => @legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q351 :); have q357 := (@plot_fun q343 (fun i => NSA.Obj.El q1) (fun i => q54) q13 q56 (fun i =>
        instLawElInternalSpaceDyn q1) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => V) q356 :); have q388 := (fun (q358 : NSA.Obj.El q343.obj) => have q387 := (fun (q359 : ShelfModel.Stage) => have q385 := (fun
        (q360 : ShelfModel.Sample → Type) (q361 : Rep q359 J q360) => have q383 := (fun (q362 : ShelfModel.Sample → ℕ) (q363 : Rep q359 n q362) => have q364 := (Transfer.Prog.rep_readType _ q22 _ _
        (@Transfer.Prog.models_push q359 _ _ _ _ n _ q362 (@Transfer.Prog.models_push q359 (PUnit.{1}) _ q14 _ J _ q360 (@Transfer.Prog.models_empty q359) q361) q363) :); have q382 := (fun (q365 : Reidx q359)
        (q366 : (i : ShelfModel.Sample) → { l : List (q360 (q365.run i) × Bool) // List.length l ≤ q362 (q365.run i) }) (q367 : Rep q365.stage q337 q366) => have q380 := (fun (q368 : Reidx q365.stage)
        (q369 : (i : ShelfModel.Sample) → (fun i => q360 (q365.run i)) (q368.run i)) (q370 : Rep q368.stage (q345 q358) q369) => have q373 := (Transfer.Prog.models_push _ q22 q1 _ q337 _ (fun i => q366 (q368.run i))
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q14 _ J _ (Rep.reidx q361 q365) q368)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q359 _ _ n q362 q363 q365) q368)) (@Rep.reidx _ q1 _ q337 q366 q367 q368) :); have q374 := (Transfer.Prog.models_push _ q197 J _ (q345 q358) _ q369 q373 q370 :); have q376 := (Transfer.Prog.rep_readType _ q22 _ _
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q14 _ J _ (Rep.reidx q361 q365) q368)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q359 _ _ n q362 q363 q365) q368)) :); have q378 := (fun (q371 : ShelfModel.Sample → Bool) (q372 : Rep q368.stage lft q371) => have q375 := (Transfer.Prog.models_push _ (fun ρ => Bool) q67 _ lft _ q371 q374 q372 :);
        (Transfer.doneBase q368.stage _ (Transfer.Prog.fits _ q201 q202 _ q1 _ q375 q376) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q368.stage Type Bool) q378 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q361 q365) q380 :) :); (Transfer.discharge _ _ q1 _ _ q364 q382 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q359 Type ℕ) q383 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q359
        (Type 1) Type) q385 :) :); (Transfer.doneClose _ _ q387 :) :); have q390 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q389 q343 :); have q391 := (@legal_auto _ _ _ (NSA.instAllLegalEl q67) lft q343 :);
        have q392 := (Transfer.Prog.plot_push _ (fun ρ => Bool) (Transfer.Prog.plot_push _ q197 q390 q346) q391 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q350 q357) (fun i => snoc q337 (q345 i) lft)
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q388 q392) :) :); (@plot_fun q342 (fun i => NSA.Obj.El J) (fun i x => Hom q2 V) q13 q55 (fun i => instLawElInternalSpaceDyn J) (fun i x => Hom.instLawZoneSpace) (fun i i_1 => Hom.eval (fun x =>
        V) (snoc q337 i_1 lft)) q394 :) :); have q397 := (@id ((Legal fun i => Hom.eval (fun x => V) (snoc q337 i lft))) q396 :); have q398 := (@congrArg _ (El V ⊤ → El V ⊤) _ (El.sum fun i => El.eval q6 (snoc q337 i lft)) HSub.hSub
        (@Hom.sum_apply _ _ _ ⊤ _ qi2 _ _ _ qi2 q6 q397) :); have q399 := (Eq.trans (@Hom.sub_apply G kx C _ q2 V _ _ q6) (congrFun' q398 (El.eval q6 q337)) :); have q400 := (congrFun' (@congrArg _ (El V ⊤ → Prop) _ _ Eq q399) 0 :);
        have q401 := (@sub_eq_zero (El V ⊤) ((instAddCommGroupEl V).toAddGroup) (El.sum fun i => El.eval q6 (snoc q337 i lft)) (El.eval q6 q337) :); have q402 := (Eq.trans (propext q341) (Eq.trans q400 (propext q401)) :); have q495 := (fun
        (q403 : Probe) => have q493 := (fun (q404 : Probe) (q405 : NSA.Obj.El (Arr q404.obj q403.obj)) (q406 : NSA.Obj.El q404.obj → NSA.Obj.El J) (q407 : Plot q406) => have q408 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q2 q404 :);
        have q409 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q404 :); have q410 := (Plot.app (Plot.app (@Hom.legal_ker G kx C q404) q408) q409 :); have q411 := (Plot.app (Plot.app (@Hom.legal_sub G kx C q404) q408) q409 :);
        have q412 := (@legal_auto _ _ _ (NSA.instAllLegalEl q14) q1 q404 :); have q414 := (plot_proof (fun (q413 : NSA.Obj.El q404.obj) => qi1) :); have q415 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Hom.legal_eval G kx C q404) q412) (fun
        (q413 : NSA.Obj.El q404.obj) => qi1) q414 :); have q421 := (fun (q416 : Probe) (q417 : NSA.Obj.El (Arr q416.obj q404.obj)) (q418 : NSA.Obj.El q416.obj → NSA.Obj.El q1) (q419 : Plot q418) => @legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q416 :); have q422 := (@plot_fun q404 (fun i => NSA.Obj.El q1) (fun i => q54) q13 q56 (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => V) q421 :);
        have q453 := (fun (q423 : NSA.Obj.El q404.obj) => have q452 := (fun (q424 : ShelfModel.Stage) => have q450 := (fun (q425 : ShelfModel.Sample → Type) (q426 : Rep q424 J q425) => have q448 := (fun (q427 : ShelfModel.Sample → ℕ)
        (q428 : Rep q424 n q427) => have q429 := (Transfer.Prog.rep_readType _ q22 _ _ (@Transfer.Prog.models_push q424 _ _ _ _ n _ q427 (@Transfer.Prog.models_push q424 (PUnit.{1}) _ q14 _ J _ q425
        (@Transfer.Prog.models_empty q424) q426) q428) :); have q447 := (fun (q430 : Reidx q424) (q431 : (i : ShelfModel.Sample) → { l : List (q425 (q430.run i) × Bool) // List.length l ≤ q427 (q430.run i) })
        (q432 : Rep q430.stage q337 q431) => have q445 := (fun (q433 : Reidx q430.stage) (q434 : (i : ShelfModel.Sample) → (fun i => q425 (q430.run i)) (q433.run i)) (q435 : Rep q433.stage (q406 q423) q434) =>
        have q438 := (Transfer.Prog.models_push _ q22 q1 _ q337 _ (fun i => q431 (q433.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q14 _ J _ (Rep.reidx q426 q430) q433)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q424 _ _ n q427 q428 q430) q433)) (@Rep.reidx _ q1 _ q337 q431 q432 q433) :); have q439 := (Transfer.Prog.models_push _ q197 J _
        (q406 q423) _ q434 q438 q435 :); have q441 := (Transfer.Prog.rep_readType _ q22 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q14 _ J _ (Rep.reidx q426 q430) q433)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q424 _ _ n q427 q428 q430) q433)) :); have q443 := (fun (q436 : ShelfModel.Sample → Bool) (q437 : Rep q433.stage lft q436) =>
        have q440 := (Transfer.Prog.models_push _ (fun ρ => Bool) q67 _ lft _ q436 q439 q437 :); (Transfer.doneBase q433.stage _ (Transfer.Prog.fits _ q201 q202 _ q1 _ q440 q441) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q433.stage Type Bool) q443 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q426 q430) q445 :) :); (Transfer.discharge _ _ q1 _ _ q429 q447 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q424 Type ℕ) q448 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q424 (Type 1) Type) q450 :) :); (Transfer.doneClose _ _ q452 :) :); have q454 := (@legal_auto _ _ _
        (@NSA.instAllLegalEl _) q389 q404 :); have q455 := (@legal_auto _ _ _ (NSA.instAllLegalEl q67) lft q404 :); have q456 := (Transfer.Prog.plot_push _ (fun ρ => Bool) (Transfer.Prog.plot_push _ q197 q454 q407) q455 :);
        have q457 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q415 q422) (fun i => snoc q337 (q406 i) lft) (@Transfer.Prog.plot_read _ _ _ _ _ _ q453 q456) :); have q488 := (fun (q458 : NSA.Obj.El q404.obj) => have q487 := (fun
        (q459 : ShelfModel.Stage) => have q485 := (fun (q460 : ShelfModel.Sample → Type) (q461 : Rep q459 J q460) => have q483 := (fun (q462 : ShelfModel.Sample → ℕ) (q463 : Rep q459 n q462) =>
        have q464 := (Transfer.Prog.rep_readType _ q22 _ _ (@Transfer.Prog.models_push q459 _ _ _ _ n _ q462 (@Transfer.Prog.models_push q459 (PUnit.{1}) _ q14 _ J _ q460 (@Transfer.Prog.models_empty q459) q461) q463) :); have q482 := (fun
        (q465 : Reidx q459) (q466 : (i : ShelfModel.Sample) → { l : List (q460 (q465.run i) × Bool) // List.length l ≤ q462 (q465.run i) }) (q467 : Rep q465.stage q337 q466) => have q480 := (fun (q468 : Reidx q465.stage)
        (q469 : (i : ShelfModel.Sample) → (fun i => q460 (q465.run i)) (q468.run i)) (q470 : Rep q468.stage (q406 q458) q469) => have q473 := (Transfer.Prog.models_push _ q22 q1 _ q337 _ (fun i => q466 (q468.run i))
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q14 _ J _ (Rep.reidx q461 q465) q468)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q459 _ _ n q462 q463 q465) q468)) (@Rep.reidx _ q1 _ q337 q466 q467 q468) :); have q474 := (Transfer.Prog.models_push _ q197 J _ (q406 q458) _ q469 q473 q470 :); have q476 := (Transfer.Prog.rep_readType _ q22 _ _
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q14 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q14 _ J _ (Rep.reidx q461 q465) q468)) (@Rep.reidx _ _ _ n _
        (@Rep.reidx q459 _ _ n q462 q463 q465) q468)) :); have q478 := (fun (q471 : ShelfModel.Sample → Bool) (q472 : Rep q468.stage rgt q471) => have q475 := (Transfer.Prog.models_push _ (fun ρ => Bool) q67 _ rgt _ q471 q474 q472 :);
        (Transfer.doneBase q468.stage _ (Transfer.Prog.fits _ q201 q202 _ q1 _ q475 q476) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q468.stage Type Bool) q478 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q461 q465) q480 :) :); (Transfer.discharge _ _ q1 _ _ q464 q482 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q459 Type ℕ) q483 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q459
        (Type 1) Type) q485 :) :); (Transfer.doneClose _ _ q487 :) :); have q489 := (@legal_auto _ _ _ (NSA.instAllLegalEl q67) rgt q404 :); have q490 := (Transfer.Prog.plot_push _ (fun ρ => Bool)
        (Transfer.Prog.plot_push _ q197 q454 q407) q489 :); have q491 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q415 q422) (fun i => snoc q337 (q406 i) rgt) (@Transfer.Prog.plot_read _ _ _ _ _ _ q488 q490) :); (Plot.app q410 (Plot.app
        (Plot.app q411 q457) q491) :) :); (@plot_fun q403 (fun i => NSA.Obj.El J) (fun i x => Obj.Sub q2) q13 q55 (fun i => instLawElInternalSpaceDyn J) (fun i x => Sub.instLawZoneSpace) (fun i => q338) q493 :) :); have q496 := (@id
        ((Legal q338)) q495 :); have q497 := (propext (@Sub.mem_meet _ _ _ ⊤ _ qi2 _ _ qi2 q6 q496) :); have q502 := (fun (q498 : NSA.Obj.El J) => have q499 := (@Hom.mem_ker G kx C ⊤ q2 V (Hom.eval (fun x => V)
        (snoc q337 q498 lft) - Hom.eval (fun x => V) (snoc q337 q498 rgt)) q6 :); have q500 := (@sub_eq_zero (El V ⊤) ((instAddCommGroupEl V).toAddGroup) (El.eval q6 (snoc q337 q498 lft)) (El.eval q6 (snoc q337 q498 rgt)) :);
        have q501 := (Eq.trans (@congrFun' _ Prop _ _ (@congrArg _ _ _ _ Eq (@Hom.sub_apply G kx C _ q2 V _ _ q6)) _) (propext q500) :); (Eq.trans (propext q499) q501 :) :); have q503 := (congr (@congrArg _ (Prop → Prop) _ _ And q402)
        (Eq.trans q497 (forall_congr q502)) :); have q504 := (implies_congr (@Eq.refl Prop (len q337 < t)) (Eq.trans (propext q340) q503) :); (Eq.trans (propext q339) q504 :) :); have q506 := (Eq.trans (propext q7) (congr q128
        (Eq.trans q336 (forall_congr q505))) :); (congrFun' (@congrArg _ (Prop → Prop) _ _ And q506) (El.eval q6 nil = x) :)
      have q509 := @congrArg _ Prop (fun x_1 => Sub.contains (Sub.meet q3 ⊓ Sub.meet q4) x_1 ∧ Hom.apply (Hom.eval (fun x => V) nil) x_1 = x) _ Exists (funext q508)
      have q510 := @congrArg _ (Prop → Prop) (Sub.contains (game n r X t i) x) _ Iff (Eq.trans (propext q5) q509)
      exact Eq.mpr (id (congrFun' q510 (∃ y, Win n r X t i x y))) q0))

  constructor
  · rintro ⟨y,⟨h,k⟩,e⟩
    exact ⟨y.eval,by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval I) (legal_auto (Path n J) I)) (plot_proof fun i => ‹Scale.Small G (Path n J)›)) (plot_fun fun J_1 r x a => legal_auto V J_1))
                       (legal_auto y I),e,h,fun p l => (k p l).1,fun p l => (k p l).2⟩
  · rintro ⟨y,l,e,h,s,k⟩
    refine ⟨El.pi y, ?_⟩
    refine Eq.mpr
             (id
               (congr
                 (congrArg And
                   (congr
                     (congrArg And
                       (forall_congr fun i_1 =>
                         implies_congr (Eq.refl (len i_1 = t))
                           (congrArg (Sub.contains (X (target r i_1 i)))
                             (El.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto V J_1)
                               (id fun I => l I)))))
                     (forall_congr fun i =>
                       implies_congr (Eq.refl (len i < t))
                         (congr
                           (congrArg And
                             (congr
                               (congrArg Eq
                                 (El.sum.congr_simp (fun i_1 => El.eval (El.pi y) (snoc i i_1 lft))
                                   (fun i_1 => y (snoc i i_1 lft))
                                   (funext fun i_1 =>
                                     El.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto V J_1)
                                       (id fun I => l I))))
                               (El.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto V J_1)
                                 (id fun I => l I))))
                           (forall_congr fun i_1 =>
                             congr
                               (congrArg Eq
                                 (El.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto V J_1)
                                   (id fun I => l I)))
                               (El.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto V J_1)
                                 (id fun I => l I)))))))
                 (congrFun'
                   (congrArg Eq
                     (El.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto V J_1) (id fun I => l I)))
                   x)))
             (?_ :
               ((∀ (i_1 : NSA.Obj.El (Path n J)), len i_1 = t → Sub.contains (X (target r i_1 i)) (y i_1)) ∧
                   ∀ (i : NSA.Obj.El (Path n J)),
                     len i < t →
                       (El.sum fun i_1 => y (snoc i i_1 lft)) = y i ∧
                         ∀ (i_1 : NSA.Obj.El J), y (snoc i i_1 lft) = y (snoc i i_1 rgt)) ∧
                 y nil = x)
    exact ⟨⟨h,fun p l => ⟨s p l,k p l⟩⟩,e⟩

@[simp] theorem target_nil (i : I) : target r (nil : Path n J) i = i := by
  (suffices q0 : ∀ {I J : Type} (r : ℕ → I → J → Bool → I) (n : ℕ) (i : I), target' r (Subtype.val (p := fun (l : List (J × Bool)) => List.length l ≤ n) (⟨[], nil._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk
     (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit J) n)⟩ : { l : List (J × Bool) // List.length l ≤ n })) i = i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q15 := Arr J (Arr (fixed Bool) I)
      have q76 := fun (q28 : ShelfModel.Stage) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q28) (@Transfer.tr_std q28 Type ℕ) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q28) (@Transfer.tr_std q28 Type Bool) :); have q74 := (fun (q29 : ShelfModel.Sample → Type)
        (q30 : Rep q28 I q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q29 (@Transfer.Prog.models_empty q28) q30 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q29 q36 q30 :);
        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q72 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q28 J q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q31
        (@Transfer.Prog.models_empty q28) q32 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr (fixed Bool) I) _ (fun i => Bool → q29 i) q35 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => q31 i → Bool → q29 i) q34 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I q15) _ (fun i => q29 i → q31 i → Bool → q29 i) q33 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q71 := (fun
        (q45 : Reidx q28) (q46 : (i : ShelfModel.Sample) → ℕ → q29 (q45.run i) → q31 (q45.run i) → Bool → q29 (q45.run i)) (q47 : Rep q45.stage r q46) => have q69 := (fun (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q45.stage n q48) =>
        have q50 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ q48 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q28 q4 _ J q31 q32 q45)) q49) :); have q68 := (fun (q51 : Reidx q45.stage)
        (q52 : (i : ShelfModel.Sample) → { l : List (q31 (q45.run (q51.run i)) × Bool) // List.length l ≤ q48 (q51.run i) }) (q53 : Rep q51.stage (I := Path n J) (α := fun (i : ShelfModel.Sample) =>
        { l : List (q31 (q45.run (q51.run i)) × Bool) // List.length l ≤ q48 (q51.run i) }) nil q52) => have q66 := (fun (q54 : Reidx q51.stage) (q55 : (i : ShelfModel.Sample) → q29 (q45.run (q51.run (q54.run i))))
        (q56 : Rep q54.stage i q55) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q45) q51) q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q29 (q45.run (q51.run (q54.run i))))
        (@Transfer.Prog.models_empty q54.stage) q57 :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx q32 q45) q51) q54 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q31 (q45.run (q51.run
        (q54.run i)))) q58 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) (Rule I J) _ r _ (fun i => q46 (q51.run (q54.run i))) q60 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q46 q47 q51) q54) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q48 (q51.run (q54.run i))) q61 (Rep.reidx (Rep.reidx q49 q51) q54) :); have q63 := (Transfer.Prog.models_push _ (fun
        (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) => { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ nil _ (fun i => q52 (q54.run i)) q62
        (@Rep.reidx _ _ _ _ q52 q53 q54) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) I _ i _ q55 q63 q56 :); have q65 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.1.2) (fun ρ =>
        target' ρ.1.1.1.2 ρ.1.2.val ρ.2) _ I _ q64 q57 :); (Transfer.doneBase q54.stage _ q65 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q30 q45) q51) q66 :) :); (Transfer.discharge _ _ (Path n J) _ _ q50 q68 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45.stage Type ℕ) q69 :) :); (Transfer.discharge _ _ (Rule I J) _ _ q44 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q72 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q74 :)
      have q88 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
      have q89 := fun {q87 : ℕ} => eq_true (@zero_le _ _ _ q88 q87)
      have q97 := fun (q81 : ShelfModel.Stage) => have q95 := (fun (q82 : ShelfModel.Sample → Type) (q83 : Rep q81 J q82) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q82 (@Transfer.Prog.models_empty q81) q83 :);
        have q93 := (fun (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q81 n q84) => have q86 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _
        (@Transfer.Prog.models_push q81 _ _ _ _ n _ q84 (@Transfer.Prog.models_push q81 (PUnit.{1}) _ q4 _ J _ q82 (@Transfer.Prog.models_empty q81) q83) q85) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q84 q90 q85 :); have q92 := (Transfer.Prog.fits _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ => ⟨[], of_eq_true q89⟩) _ (Path n J) _ q91 q86 :);
        (Transfer.doneBase q81 _ q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 (Type 1) Type) q95 :)
      have q116 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q114 := (fun (q2 : ShelfModel.Sample → Type)
        (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q10 q3 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q112 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5
        (@Transfer.Prog.models_empty q1) q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr (fixed Bool) I) _ (fun i => Bool → q2 i) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => q5 i → Bool → q2 i) q8 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I q15) _ (fun i => q2 i → q5 i → Bool → q2 i) q7 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q111 := (fun
        (q20 : Reidx q1) (q21 : (i : ShelfModel.Sample) → ℕ → q2 (q20.run i) → q5 (q20.run i) → Bool → q2 (q20.run i)) (q22 : Rep q20.stage r q21) => have q109 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q20.stage n q23) =>
        have q107 := (fun (q25 : Reidx q20.stage) (q26 : (i : ShelfModel.Sample) → q2 (q20.run (q25.run i))) (q27 : Rep q25.stage i q26) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q20.run
        (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q20) q25) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q20.run (q25.run i))) q77 (Rep.reidx
        (Rep.reidx q6 q20) q25) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2) (Rule I J) _ r _ (fun i => q21 (q25.run i)) q78 (Rep.reidx q22 q25) :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q23 (q25.run i)) q79 (Rep.reidx q24 q25) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q6 q20) q25)) (Rep.reidx q24 q25)) :); have q99 := (Transfer.Prog.models_push _ (fun
        (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ℕ → ρ.1.2 → ρ.2 → Bool → ρ.1.2)) × ℕ) => { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ nil _ (fun i => ⟨[], of_eq_true q89⟩) q80 q98 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2) I _ i _ q26 q99 q27 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q100 :); have q102 := (Transfer.tr_eq _ _ (target
        (n := n) r nil i) _ _ _ q101 q27 :); have q105 := (fun (q103 : ShelfModel.Sample) => @q0 (q2 (q20.run (q25.run q103))) (q5 (q20.run (q25.run q103))) (q21 (q25.run q103)) (q23 (q25.run q103)) (q26 q103) :);
        (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q102 q105) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q20) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage Type ℕ) q109 :) :);
        (Transfer.discharge _ _ (Rule I J) _ _ q19 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q114 :)
      exact Transfer.doneClose _ _ q116); clear n I J r target_nil i; intro I J r n i); rfl

theorem game_zero (lX : Legal X) (i : I) : game n r X 0 i = X i := by
  ext x
  rw [mem_game n r X lX]
  constructor
  · rintro ⟨y,h⟩
    simpa [h.nil] using h.leaf nil len_nil
  · intro h
    refine ⟨fun _ => x,by exact fun I => plot_fun fun J_1 r x_1 a => legal_auto x J_1,rfl,?_,?_,?_⟩
    · simpa
    all_goals intro p l; exact (not_lt_of_ge (by (suffices q0 : ∀ {J : Type} (n : ℕ) (p : { l : List (J × Bool) // List.length l ≤ n }), OfNat.ofNat (nat_lit 0) ≤ List.length p.val from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q27 := fun (q11 : ShelfModel.Stage) => have q25 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 J q12) => have q23 := (fun (q14 : ShelfModel.Sample → ℕ)
                                                       (q15 : Rep q11 n q14) => have q16 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _
                                                       (@Transfer.Prog.models_push q11 _ _ _ _ n _ q14 (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ J _ q12 (@Transfer.Prog.models_empty q11) q13) q15) :); have q22 := (fun
                                                       (q17 : Reidx q11) (q18 : (i : ShelfModel.Sample) → { l : List (q12 (q17.run i) × Bool) // List.length l ≤ q14 (q17.run i) }) (q19 : Rep q17.stage p q18) =>
                                                       have q20 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q18
                                                       (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q11 _ _ J q12 q13 q17))
                                                       (@Rep.reidx q11 _ _ n q14 q15 q17)) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q20 (@Transfer.tr_std q17.stage Type ℕ) :);
                                                       (Transfer.doneBase q17.stage _ q21 :) :); (Transfer.discharge _ _ (Path n J) _ _ q16 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q23 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q25 :)
                                                     have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q36 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                                       have q6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _
                                                       (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q35 := (fun (q7 : Reidx q1)
                                                       (q8 : (i : ShelfModel.Sample) → { l : List (q2 (q7.run i) × Bool) // List.length l ≤ q4 (q7.run i) }) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                       (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℕ 0) :); have q28 := (Transfer.Prog.models_push _ (fun
                                                       (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q8 (@Transfer.Prog.models_push _ _ _ _ _ n _ _
                                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ J q2 q3 q7)) (@Rep.reidx q1 _ _ n q4 q5 q7)) q9 :);
                                                       have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len p) _ (fun i => List.length
                                                       (q8 i).val) q10 q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => @q0 (q2 (q7.run q32)) (q4 (q7.run q32))
                                                       (q8 q32) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q31 q33) :) :); (Transfer.discharge _ _ (Path n J) _ _ q6 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std q1 Type ℕ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :)
                                                     exact Transfer.doneClose _ _ q40); rename_i qc1 qc0; clear n J qc1 qc0 r game_zero p l; intro J n p); omega) l).elim

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem game_succ (lX : Legal X) (i : I) {t : ℕˢ} (tn : t < n) :
    game n r X (t+1) i = ⋁ₕ j,
      (game n r X t (r t i j lft) ⊓ game n r X t (r t i j rgt)) := by
  have m := @mem_game _ _ _ _ n I J _ _ r X lX
  have tn' : 0 < t+1 := by (suffices q0 : ∀ {t : ℕ}, 0 < t + 1 from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q14 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q12 := (fun
                                 (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _
                                 (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q5 (@Transfer.tr_std q1 ℕ 1) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q6 :); have q8 := (Transfer.Prog.models_push _
                                 (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q2 i + 1) q4 q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q8 :); have q11 := (Transfer.finish _ _ q9 (fun
                                 (q10 : ShelfModel.Sample) => @q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                               exact Transfer.doneClose _ _ q14); clear t tn; intro t); omega
  have nn : 0 < n := by (suffices q0 : ∀ {t : ℕ} (n : ℕ), t < n → 0 < n from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                              have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                              have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℕ 0) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                              ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q11 (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun
                              (q14 : ShelfModel.Sample) => q0 _ (q10 q14)) :); (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ tn _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _
                              (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                            exact Transfer.doneClose _ _ q21); rename_i qc1 _; clear n qc1 game_succ t tn m tn'; intro t n tn); omega
  apply le_antisymm
  · rw [←leAt_top]
    intro x hx; obtain ⟨y,h⟩ := m.mp hx
    have ly := h.lic
    have k : len (nil : Path n J) < t+1 := len_nil ▸ tn'
    rw [←h.nil,←h.sum nil k]
    refine Sub.sum_mem_join (hx := by (set_option backward.isDefEq.respectTransparency false in
                                       let q12 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
                                       let q23 := fun (ρ : Sigma q12) => ρ.1.1.2
                                       exact fun (q1 : Probe) => have q43 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El J) (q5 : Plot q4) => have q38 := (fun (q6 : NSA.Obj.El q2.obj) =>
                                         have q37 := (fun (q7 : ShelfModel.Stage) => have q35 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q7 J q8) => have q33 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q7 n q10) =>
                                         have q13 := (Transfer.Prog.rep_readType _ q12 _ _ (@Transfer.Prog.models_push q7 _ _ _ _ n _ q10 (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ J _ q8 (@Transfer.Prog.models_empty q7) q9) q11) :);
                                         have q32 := (fun (q14 : Reidx q7) (q15 : (i : ShelfModel.Sample) → { l : List (q8 (q14.run i) × Bool) // List.length l ≤ q10 (q14.run i) }) (q16 : (Rep q14.stage (I := Path n J) (α := fun
                                         (i : ShelfModel.Sample) => { l : List (q8 (q14.run i) × Bool) // List.length l ≤ q10 (q14.run i) }) nil q15 :)) => have q30 := (fun (q17 : Reidx q14.stage) (q18 : (i : ShelfModel.Sample) → (fun i =>
                                         q8 (q14.run i)) (q17.run i)) (q19 : Rep q17.stage (q4 q6) q18) => have q22 := (Transfer.Prog.models_push _ q12 (Path n J) _ nil _ (fun i => q15 (q17.run i))
                                         (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q9 q14) q17)) (@Rep.reidx _ _ _ n _
                                         (@Rep.reidx q7 _ _ n q10 q11 q14) q17)) (@Rep.reidx _ _ _ _ q15 q16 q17) :); have q24 := (Transfer.Prog.models_push _ q23 J _ (q4 q6) _ q18 q22 q19 :);
                                         have q26 := (Transfer.Prog.rep_readType _ q12 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
                                         (@Rep.reidx _ _ _ J _ (Rep.reidx q9 q14) q17)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q7 _ _ n q10 q11 q14) q17)) :); have q28 := (fun (q20 : ShelfModel.Sample → Bool) (q21 : Rep q17.stage lft q20) =>
                                         have q25 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ lft _ q20 q24 q21 :); have q27 := (Transfer.Prog.fits _ (fun (ρ : (_ : Sigma q23) × Bool) =>
                                         { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun ρ => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨ρ.1.1.2.val ++ [(ρ.1.2, ρ.2)], snoc._proof_1 ρ h⟩ else ρ.1.1.2) _
                                         (Path n J) _ q25 q26 :); (Transfer.doneBase q17.stage _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type Bool) q28 :) :); (Transfer.discharge _ _ _ _ _
                                         (Rep.reidx q9 q14) q30 :) :); (Transfer.discharge _ _ (Path n J) _ _ q13 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℕ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                         (@Transfer.tr_std q7 (Type 1) Type) q35 :) :); (Transfer.doneClose _ _ q37 :) :); have q39 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) q12
                                         (Path n J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) nil) q2 :);
                                         have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed Bool)) lft q2 :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => Bool) (Transfer.Prog.plot_push _ q23 q39 q5) q40 :);
                                         (@Plot.app _ _ _ _ _ _ _ _ (ly q2) (fun i => snoc nil (q4 i) lft) (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q41) :) :);
                                         (@plot_fun q1 (fun i => NSA.Obj.El J) (fun i x => El V ⊤) (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)) (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawElWitnessPinSpace) (fun i j => y
                                            (snoc nil j lft)) q43 :))) ?_
    intro j
    suffices ∀ b, y (snoc nil j b) ∈ₕ game n r X t (r t i j b) from
      Sub.mem_inf.mpr ⟨this _, h.fork nil k j ▸ this _⟩
    intro b
    rw [snoc_nil,m]
    refine ⟨fun p => y (cons j b p),by (set_option backward.isDefEq.respectTransparency false in
                                        let q5 := Path n J
                                        let q13 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
                                        let q24 := fun (ρ : Sigma q13) => ρ.1.1.2
                                        have q40 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × ℕ)))
                                        exact fun (q1 : Probe) => have q46 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q39 := (fun (q7 : NSA.Obj.El q2.obj) =>
                                          have q38 := (fun (q8 : ShelfModel.Stage) => have q36 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q8 J q9) => have q34 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q8 n q11) =>
                                          have q14 := (Transfer.Prog.rep_readType _ q13 _ _ (@Transfer.Prog.models_push q8 _ _ _ _ n _ q11 (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ J _ q9
                                          (@Transfer.Prog.models_empty q8) q10) q12) :); have q33 := (fun (q15 : Reidx q8) (q16 : (i : ShelfModel.Sample) → { l : List (q9 (q15.run i) × Bool) // List.length l ≤ q11 (q15.run i) })
                                          (q17 : Rep q15.stage (q4 q7) q16) => have q31 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → (fun i => q9 (q15.run i)) (q18.run i)) (q20 : Rep q18.stage j q19) =>
                                          have q23 := (Transfer.Prog.models_push _ q13 q5 _ (q4 q7) _ (fun i => q16 (q18.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                                          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q10 q15) q18)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q8 _ _ n q11 q12 q15) q18)) (@Rep.reidx _ q5 _ _ q16 q17 q18) :);
                                          have q25 := (Transfer.Prog.models_push _ q24 J _ j _ q19 q23 q20 :); have q27 := (Transfer.Prog.rep_readType _ q13 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                          (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q10 q15) q18)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q8 _ _ n q11 q12 q15) q18)) :); have q29 := (fun
                                          (q21 : ShelfModel.Sample → Bool) (q22 : Rep q18.stage b q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q21 q25 q22 :); have q28 := (Transfer.Prog.fits _ (fun
                                          (ρ : (_ : Sigma q24) × Bool) => { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun ρ => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then
                                          ⟨(ρ.1.2, ρ.2) :: ρ.1.1.2.val, cons._proof_1 ρ h⟩ else ρ.1.1.2) _ q5 _ q26 q27 :); (Transfer.doneBase q18.stage _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                          (@Transfer.tr_std q18.stage Type Bool) q29 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q10 q15) q31 :) :); (Transfer.discharge _ _ q5 _ _ q14 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                          (@Transfer.tr_std q8 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 1) Type) q36 :) :); (Transfer.doneClose _ _ q38 :) :); have q41 := (@legal_auto _ _ _ q40
                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) q2 :);
                                          have q42 := (Transfer.Prog.plot_push _ q24 (Transfer.Prog.plot_push _ q13 q41 q6) (@legal_auto _ _ _ (NSA.instAllLegalEl J) j q2) :); have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                          (fixed Bool)) b q2 :); have q44 := (Transfer.Prog.plot_push _ (fun ρ => Bool) q42 q43 :); (@Plot.app _ _ _ _ _ _ _ _ (ly q2) (fun i => cons j b (q4 i))
                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q44) :) :); (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => El V ⊤) (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)) (fun i =>
                                                                                                   instLawElInternalSpaceDyn q5) (fun i x => instLawElWitnessPinSpace) (fun i p => y (cons j b p)) q46 :)),rfl,?_,?_,?_⟩
    · rintro p rfl
      rw [←target_cons r tn]
      exact h.leaf _ (len_cons tn _ _)
    all_goals
      intro p l
      have u : len p+1 < n := by
        revert tn l; (suffices q0 : ∀ {t : ℕ} (n : ℕ) {J : Type} (p : { l : List (J × Bool) // List.length l ≤ n }), t < n → List.length p.val < t → List.length p.val + OfNat.ofNat (nat_lit 1) < n from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q31 := fun (q15 : ShelfModel.Stage) => have q29 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q15 J q16) => have q27 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q15 n q18) =>
                           have q20 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q15 _ _ _ _ n _ q18
                           (@Transfer.Prog.models_push q15 (PUnit.{1}) _ _ _ J _ q16 (@Transfer.Prog.models_empty q15) q17) q19) :); have q26 := (fun (q21 : Reidx q15)
                           (q22 : (i : ShelfModel.Sample) → { l : List (q16 (q21.run i) × Bool) // List.length l ≤ q18 (q21.run i) }) (q23 : Rep q21.stage p q22) => have q24 := (Transfer.Prog.models_push _ (fun
                           (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q22 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                           (@Transfer.Prog.models_empty _) (@Rep.reidx q15 _ _ J q16 q17 q21)) (@Rep.reidx q15 _ _ n q18 q19 q21)) q23 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q24
                           (@Transfer.tr_std q21.stage Type ℕ) :); (Transfer.doneBase q21.stage _ q25 :) :); (Transfer.discharge _ _ (Path n J) _ _ q20 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℕ) q27 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q29 :)
                         have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q49 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q47 := (fun
                           (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 J q6) => have q8 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _
                           (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q6 (@Transfer.Prog.models_empty q1) q7) q5) :); have q46 := (fun (q9 : Reidx q1)
                           (q10 : (i : ShelfModel.Sample) → { l : List (q6 (q9.run i) × Bool) // List.length l ≤ q4 (q9.run i) }) (q11 : Rep q9.stage p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i =>
                           q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :);
                           have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q32 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                           { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q10 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q9.stage)
                           (@Rep.reidx q1 _ _ J q6 q7 q9)) (Rep.reidx q5 q9)) q11 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                           (len p) _ (fun i => List.length (q10 i).val) (@Transfer.Prog.models_empty q9.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) q34 (Rep.reidx q3 q9) :);
                           have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (len p) 1) _
                           (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q34 (@Transfer.tr_std _ ℕ _)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len p + 1) _ (fun i => List.length (q10 i).val + 1)
                           (@Transfer.Prog.models_empty q9.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q38 (Rep.reidx q5 q9) :); have q40 := (Transfer.Prog.tr_readProp _
                           (fun ρ => ρ.1.2 < ρ.2) _ _ q39 :); have q41 := (Transfer.tr_arrow _ _ _ _ q14 (Transfer.tr_arrow _ _ _ _ q36 q40) :); have q44 := (fun (q42 : ShelfModel.Sample) => @q0 (q2 (q9.run q42)) (q4 (q9.run q42)) (q6
                           (q9.run q42)) (q10 q42) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.discharge _ _ (Path n J) _ _ q8 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                           (Type 1) Type) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :)
                         exact Transfer.doneClose _ _ q53); rename_i qc1 qc0; clear n J qc1 qc0 r game_succ t m tn' nn hx y h ly k j p; intro t n J p); omega
      have a : len (cons j b p) < t+1 := (len_cons (l.trans tn) _ _) ▸ by
        revert l; (suffices q0 : ∀ {J : Type} (n : ℕ) (p : { l : List (J × Bool) // List.length l ≤ n }) {t : ℕ}, List.length p.val < t → List.length p.val + OfNat.ofNat (nat_lit 1) < t + OfNat.ofNat (nat_lit 1) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      have q28 := fun (q12 : ShelfModel.Stage) => have q26 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 J q13) => have q24 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12 n q15) =>
                        have q17 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q12 _ _ _ _ n _ q15
                        (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ J _ q13 (@Transfer.Prog.models_empty q12) q14) q16) :); have q23 := (fun (q18 : Reidx q12)
                        (q19 : (i : ShelfModel.Sample) → { l : List (q13 (q18.run i) × Bool) // List.length l ≤ q15 (q18.run i) }) (q20 : Rep q18.stage p q19) => have q21 := (Transfer.Prog.models_push _ (fun
                        (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q19 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                        (@Transfer.Prog.models_empty _) (@Rep.reidx q12 _ _ J q13 q14 q18)) (@Rep.reidx q12 _ _ n q15 q16 q18)) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q21
                        (@Transfer.tr_std q18.stage Type ℕ) :); (Transfer.doneBase q18.stage _ q22 :) :); (Transfer.discharge _ _ (Path n J) _ _ q17 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q24 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q26 :)
                      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q48 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                        have q6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4
                        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q47 := (fun (q7 : Reidx q1)
                        (q8 : (i : ShelfModel.Sample) → { l : List (q2 (q7.run i) × Bool) // List.length l ≤ q4 (q7.run i) }) (q9 : Rep q7.stage p q8) => have q29 := (Transfer.Prog.models_push _ (fun
                        (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q8 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                        (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ J q2 q3 q7)) (@Rep.reidx q1 _ _ n q4 q5 q7)) q9 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :);
                        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len p) _ (fun i => List.length (q8 i).val) (@Transfer.Prog.models_empty q7.stage) q30 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
                        (@instAddHy._proof_1 ℕ instAddNat (len p) 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q31 (@Transfer.tr_std _ ℕ _)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len p + 1) _ (fun i =>
                        List.length (q8 i).val + 1) (@Transfer.Prog.models_empty q7.stage) q34 :); have q45 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q7.stage t q10) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                        (fixed ℕ) _ t _ q10 q31 q11 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q10
                        (@Transfer.Prog.models_empty q7.stage) q11 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q36 (@Transfer.tr_std q7.stage ℕ 1) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
                        (@instAddHy._proof_1 ℕ instAddNat t 1) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q10 i + 1) q35 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                        ρ.1.2 < ρ.2) _ _ q39 :); have q43 := (fun (q41 : ShelfModel.Sample) => @q0 (q2 (q7.run q41)) (q4 (q7.run q41)) (q8 q41) (q10 q41) :); have q44 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ q33 q40) q43 :);
                        (Transfer.doneBase q7.stage _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q45 :) :); (Transfer.discharge _ _ (Path n J) _ _ q6 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _
                        (@Transfer.tr_std q1 Type ℕ) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
                      exact Transfer.doneClose _ _ q52); rename_i qc1 qc0; clear n J qc1 qc0 r game_succ t tn m tn' nn hx y h ly k j p u; intro J n p t); omega
    · simpa only [snoc_cons u] using h.sum _ a
    · simpa only [snoc_cons u] using h.fork _ a
  · refine Sub.join_le (hU := by exact fun I_1 => plot_fun fun J_1 r_1 x a => Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                   (Plot.app (legal_game J_1) (legal_auto V J_1)) (legal_auto n J_1)) (legal_auto I J_1)) (legal_auto J J_1)) (plot_proof fun i => ‹Scale.Small G (Path n J)›)) (plot_proof fun i => ‹Scale.Small G J›))
                                   (legal_auto r J_1)) (lX J_1)) (legal_auto t J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (fixed Bool) J_1)) (legal_auto I J_1)) (Plot.app (legal_ieval_const (ieval
                                   (ieval r t) i) J_1) a)) (legal_auto lft J_1)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_game J_1) (legal_auto V J_1)) (legal_auto n J_1))
      (legal_auto I J_1)) (legal_auto J J_1)) (plot_proof fun i => ‹Scale.Small G (Path n J)›)) (plot_proof fun i => ‹Scale.Small G J›)) (legal_auto r J_1)) (lX J_1)) (legal_auto t J_1)) (Plot.app (Plot.app (Plot.app (Plot.app
      (legal_ieval J_1) (legal_auto (fixed Bool) J_1)) (legal_auto I J_1)) (Plot.app (legal_ieval_const (ieval (ieval r t) i) J_1) a)) (legal_auto rgt J_1)))) ?_
    intro j; rw [←leAt_top]; intro x hx
    rw [Sub.mem_inf,m,m] at hx
    obtain ⟨⟨y,hy⟩,z,hz⟩ := hx
    have ly := hy.lic; have lz := hz.lic
    let w (k : J) (b : fixed Bool) (p : Path n J) :=
      if k = j then (if b = lft then y p else z p) else 0
    have hw k b : Win n r X t (r t i k b) (if k = j then x else 0) (w k b) := by
      unfold w
      by_cases e : k = j
      · subst k; simp only [if_true]
        by_cases e : b = lft
        · subst b; simpa using hy
        · have : b = rgt := by (suffices q0 : ∀ (b : Bool), ¬b = false → b = true from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 b q2) => have q4 := (Transfer.tr_eq _ _ _ lft _ _ q3 (@Transfer.tr_std q1 Bool false) :);
                                     have q10 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), ¬q2 (q5.run i) = false) => have q7 := (Transfer.tr_eq _ _ _ rgt _ _ (Rep.reidx q3 q5) (@Transfer.tr_std q5.stage Bool true) :);
                                     have q9 := (Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0 _ (q6 q8)) :); (Transfer.doneBase q5.stage _ q9 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_not _ _ q4) q10 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q12 :)
                                   exact Transfer.doneClose _ _ q14); clear b e; intro b e); cases b <;> simp_all
          subst b; simp only [if_neg e]; exact hz
      simp only [if_neg e]
      refine ⟨by exact fun I => plot_fun fun J_1 r x a => legal_auto 0 J_1,rfl,?_,?_,?_⟩ <;> simp
    let a (p : Path n J) := if len p = 0 then x else w (head p j) (bit p) (tail p)
    have a0 : a nil = x := if_pos len_nil
    have ac {p : Path n J} (u : len p < n) k b : a (cons k b p) = w k b p := by
      obtain ⟨l,h,g,e⟩ := cons_props u k j b
      have : len p+1 ≠ 0 := by (suffices q0 : ∀ {J : Type} (n : ℕ) {p : { l : List (J × Bool) // List.length l ≤ n }}, ¬List.length p.val + OfNat.ofNat (nat_lit 1) = OfNat.ofNat (nat_lit 0) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q26 := fun (q10 : ShelfModel.Stage) => have q24 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q10 J q11) => have q22 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q10 n q13) =>
                                     have q15 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q10 _ _ _ _ n _ q13
                                     (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ J _ q11 (@Transfer.Prog.models_empty q10) q12) q14) :); have q21 := (fun (q16 : Reidx q10)
                                     (q17 : (i : ShelfModel.Sample) → { l : List (q11 (q16.run i) × Bool) // List.length l ≤ q13 (q16.run i) }) (q18 : Rep q16.stage p q17) => have q19 := (Transfer.Prog.models_push _ (fun
                                     (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q17 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                     (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q10 _ _ J q11 q12 q16)) (@Rep.reidx q10 _ _ n q13 q14 q16)) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
                                     List.length ρ.2.val) _ (fixed ℕ) _ q19 (@Transfer.tr_std q16.stage Type ℕ) :); (Transfer.doneBase q16.stage _ q20 :) :); (Transfer.discharge _ _ (Path n J) _ _ q15 q21 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q24 :)
                                   have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q37 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                     have q6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4
                                     (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q36 := (fun (q7 : Reidx q1)
                                     (q8 : (i : ShelfModel.Sample) → { l : List (q2 (q7.run i) × Bool) // List.length l ≤ q4 (q7.run i) }) (q9 : Rep q7.stage p q8) => have q27 := (Transfer.Prog.models_push _ (fun
                                     (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ p _ q8 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                     (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ J q2 q3 q7)) (@Rep.reidx q1 _ _ n q4 q5 q7)) q9 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (Transfer.doneClose _ _ q26) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len p) _ (fun i => List.length (q8 i).val) (@Transfer.Prog.models_empty q7.stage) q28 :);
                                     have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q29 (@Transfer.tr_std q7.stage ℕ 1) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat
                                     (len p) 1) _ q30 :); have q32 := (Transfer.tr_eq _ _ _ _ _ _ q31 (@Transfer.tr_std q7.stage ℕ 0) :); have q34 := (fun (q33 : ShelfModel.Sample) => @q0 (q2 (q7.run q33)) (q4 (q7.run q33)) (q8 q33) :);
                                     have q35 := (Transfer.finish _ _ (Transfer.tr_not _ _ q32) q34 :); (Transfer.doneBase q7.stage _ q35 :) :); (Transfer.discharge _ _ (Path n J) _ _ q6 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q1 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :)
                                   exact Transfer.doneClose _ _ q41); rename_i qc1 qc0; clear n J qc1 qc0 r game_succ tn m nn j y hy z hz ly lz w hw a a0 p u k l h g e; intro J n p); omega
      unfold a; rw [l,if_neg this,g,e,h]
    rw [m]
    suffices ∀ p, len p < t+1 →
        (∑ₑ j, a (snoc p j lft)) = a p ∧ ∀ j, a (snoc p j lft) = a (snoc p j rgt) by
      refine ⟨a,by (set_option backward.isDefEq.respectTransparency false in
                    let q5 := Path n J
                    let q14 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
                    have q28 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × ℕ)))
                    exact fun (q1 : Probe) => have q111 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                      (GermKit.U.standard Type)) (fixed ℕ) q2 :); have q27 := (fun (q8 : NSA.Obj.El q2.obj) => have q26 := (fun (q9 : ShelfModel.Stage) => have q24 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q9 J q10) =>
                      have q22 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9 n q12) => have q15 := (Transfer.Prog.rep_readType _ q14 _ _ (@Transfer.Prog.models_push q9 _ _ _ _ n _ q12 (@Transfer.Prog.models_push q9
                      (PUnit.{1}) _ _ _ J _ q10 (@Transfer.Prog.models_empty q9) q11) q13) :); have q21 := (fun (q16 : Reidx q9) (q17 : (i : ShelfModel.Sample) → { l : List (q10 (q16.run i) × Bool) // List.length l ≤ q12 (q16.run i) })
                      (q18 : Rep q16.stage (q4 q8) q17) => have q19 := (Transfer.Prog.models_push _ q14 q5 _ (q4 q8) _ q17 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                      (@Transfer.Prog.models_empty _) (@Rep.reidx q9 _ _ J q10 q11 q16)) (@Rep.reidx q9 _ _ n q12 q13 q16)) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q19
                      (@Transfer.tr_std q16.stage Type ℕ) :); (Transfer.doneBase q16.stage _ q20 :) :); (Transfer.discharge _ _ q5 _ _ q15 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℕ) q22 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 1) Type) q24 :) :); (Transfer.doneClose _ _ q26 :) :); have q29 := (@legal_auto _ _ _ q28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ)
                      (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) q2 :); have q30 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 (Transfer.Prog.plot_push _ q14 q29 q6) :);
                      have q31 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q2) q7) (fun i => len (q4 i)) q30 :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q2 :); have q33 := (@legal_auto _ _ _
                      (@Obj.instAllLegalEl G kx C ⊤ V) x q2 :); have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q2 :); have q59 := (fun (q35 : NSA.Obj.El q2.obj) => have q58 := (fun
                      (q36 : ShelfModel.Stage) => have q56 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q36 J q37) => have q54 := (fun (q39 : ShelfModel.Sample → ℕ) (q40 : Rep q36 n q39) =>
                      have q41 := (Transfer.Prog.rep_readType _ q14 _ _ (@Transfer.Prog.models_push q36 _ _ _ _ n _ q39 (@Transfer.Prog.models_push q36 (PUnit.{1}) _ _ _ J _ q37 (@Transfer.Prog.models_empty q36) q38) q40) :);
                      have q53 := (fun (q42 : Reidx q36) (q43 : (i : ShelfModel.Sample) → { l : List (q37 (q42.run i) × Bool) // List.length l ≤ q39 (q42.run i) }) (q44 : Rep q42.stage (q4 q35) q43) => have q51 := (fun
                      (q45 : Reidx q42.stage) (q46 : (i : ShelfModel.Sample) → (fun i => q37 (q42.run i)) (q45.run i)) (q47 : Rep q45.stage j q46) => have q48 := (Transfer.Prog.models_push _ q14 q5 _ (q4 q35) _ (fun i => q43 (q45.run i))
                      (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q38 q42) q45)) (@Rep.reidx _ _ _ n _
                      (@Rep.reidx q36 _ _ n q39 q40 q42) q45)) (@Rep.reidx _ q5 _ _ q43 q44 q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q46 q48 q47 :); have q50 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.2)
                      (fun ρ => (List.headD ρ.1.2.val (ρ.2, false)).1) _ J _ q49 (Rep.reidx (Rep.reidx q38 q42) q45) :); (Transfer.doneBase q45.stage _ q50 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q38 q42) q51 :) :);
                      (Transfer.discharge _ _ q5 _ _ q41 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type ℕ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q56 :) :);
                      (Transfer.doneClose _ _ q58 :) :); have q60 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push _ q14 q29 q6) (@legal_auto _ _ _ (NSA.instAllLegalEl J) j q2) :);
                      have q61 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q2) q34) (fun i => head (q4 i) j) (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q60) :); have q62 := (Plot.app q61 (@legal_auto _ _ _
                      (NSA.instAllLegalEl J) j q2) :); have q63 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (fixed Bool) q2 :); have q82 := (fun (q64 : NSA.Obj.El q2.obj) => have q81 := (fun
                      (q65 : ShelfModel.Stage) => have q79 := (fun (q66 : ShelfModel.Sample → Type) (q67 : Rep q65 J q66) => have q77 := (fun (q68 : ShelfModel.Sample → ℕ) (q69 : Rep q65 n q68) =>
                      have q70 := (Transfer.Prog.rep_readType _ q14 _ _ (@Transfer.Prog.models_push q65 _ _ _ _ n _ q68 (@Transfer.Prog.models_push q65 (PUnit.{1}) _ _ _ J _ q66 (@Transfer.Prog.models_empty q65) q67) q69) :);
                      have q76 := (fun (q71 : Reidx q65) (q72 : (i : ShelfModel.Sample) → { l : List (q66 (q71.run i) × Bool) // List.length l ≤ q68 (q71.run i) }) (q73 : Rep q71.stage (q4 q64) q72) =>
                      have q74 := (Transfer.Prog.models_push _ q14 q5 _ (q4 q64) _ q72 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
                      (@Rep.reidx q65 _ _ J q66 q67 q71)) (@Rep.reidx q65 _ _ n q68 q69 q71)) q73 :); have q75 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => List.headD (List.map Prod.snd ρ.2.val) false) _ (fixed Bool) _ q74
                      (@Transfer.tr_std q71.stage Type Bool) :); (Transfer.doneBase q71.stage _ q75 :) :); (Transfer.discharge _ _ q5 _ _ q70 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type ℕ) q77 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 1) Type) q79 :) :); (Transfer.doneClose _ _ q81 :) :); have q83 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q82 (Transfer.Prog.plot_push _ q14 q29 q6) :);
                      have q84 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q2) q63) (fun i => bit (q4 i)) q83 :); have q85 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed Bool)) lft q2 :); have q105 := (fun
                      (q86 : NSA.Obj.El q2.obj) => have q104 := (fun (q87 : ShelfModel.Stage) => have q102 := (fun (q88 : ShelfModel.Sample → Type) (q89 : Rep q87 J q88) => have q100 := (fun (q90 : ShelfModel.Sample → ℕ)
                      (q91 : Rep q87 n q90) => have q92 := (Transfer.Prog.rep_readType _ q14 _ _ (@Transfer.Prog.models_push q87 _ _ _ _ n _ q90 (@Transfer.Prog.models_push q87 (PUnit.{1}) _ _ _ J _ q88
                      (@Transfer.Prog.models_empty q87) q89) q91) :); have q99 := (fun (q93 : Reidx q87) (q94 : (i : ShelfModel.Sample) → { l : List (q88 (q93.run i) × Bool) // List.length l ≤ q90 (q93.run i) }) (q95 : Rep q93.stage
                      (q4 q86) q94) => have q96 := (Transfer.Prog.models_push _ q14 q5 _ (q4 q86) _ q94 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
                      (@Rep.reidx q87 _ _ J q88 q89 q93)) (@Rep.reidx q87 _ _ n q90 q91 q93)) q95 :); have q97 := (Transfer.Prog.rep_readType _ q14 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                      (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q87 _ _ J q88 q89 q93)) (@Rep.reidx q87 _ _ n q90 q91 q93)) :); have q98 := (Transfer.Prog.fits _ (fun (ρ : Sigma q14) =>
                      { l : List (ρ.1.1.2 × Bool) // List.length l ≤ ρ.1.2 }) (fun ρ => ⟨List.tail ρ.2.val, tail._proof_1 ρ⟩) _ q5 _ q96 q97 :); (Transfer.doneBase q93.stage _ q98 :) :); (Transfer.discharge _ _ q5 _ _ q92 q99 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 Type ℕ) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 1) Type) q102 :) :); (Transfer.doneClose _ _ q104 :) :);
                      have q106 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 (Transfer.Prog.plot_push _ q14 q29 q6) :); have q107 := (@Plot.app _ _ _ _ _ _ _ _ (ly q2) (fun i => tail (q4 i)) q106 :); have q108 := (@Plot.app _ _ _ _ _ _ _ _
                      (lz q2) (fun i => tail (q4 i)) q106 :); have q109 := (@legal_auto _ _ _ (@Obj.instAllLegalEl G kx C ⊤ V) 0 q2 :); have q110 := (plot_ite q62 (plot_ite (Plot.app q84 q85) q107 q108) q109 :); (plot_ite
                      (Plot.app q31 q32) q33 q110 :) :); (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => El V ⊤) (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)) (fun i => instLawElInternalSpaceDyn q5) (fun i x =>
                                                            instLawElWitnessPinSpace) (fun i p => if len p = 0 then x else w (head p j) (bit p) (tail p)) q111 :)),a0,?_,fun p l => (this p l).1,fun p l => (this p l).2⟩
      intro p l
      rcases cases_path p with rfl|⟨q,k,b,u,rfl⟩
      · rw [len_nil] at l; exact (tn'.ne l).elim
      rw [len_cons u] at l; rw [ac u,target_cons r u]
      obtain rfl := add_right_cancel l
      exact (hw k b).leaf q rfl
    intro p l
    rcases cases_path p with rfl|⟨q,k,b,u,rfl⟩
    · have : len (nil : Path n J) < n := len_nil ▸ nn
      simp only [snoc_nil,ac this,(hw _ _).nil,a0]
      rw [El.sum_eq_single j]; all_goals simp
      intro a ne eq; contradiction
    rw [len_cons u] at l
    have lt : len q < t := by (suffices qqq0 : ∀ {J : Type} (n : ℕ) (q : { l : List (J × Bool) // List.length l ≤ n }) {t : ℕ}, List.length q.val + OfNat.ofNat (nat_lit 1) < t + OfNat.ofNat (nat_lit 1) → List.length q.val < t from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have qq28 := fun (qq12 : ShelfModel.Stage) => have qq26 := (fun (qq13 : ShelfModel.Sample → Type) (qq14 : Rep qq12 J qq13) => have qq24 := (fun (qq15 : ShelfModel.Sample → ℕ) (qq16 : Rep qq12 n qq15) =>
                                    have qq17 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push qq12 _ _ _ _ n _ qq15
                                    (@Transfer.Prog.models_push qq12 (PUnit.{1}) _ _ _ J _ qq13 (@Transfer.Prog.models_empty qq12) qq14) qq16) :); have qq23 := (fun (qq18 : Reidx qq12)
                                    (qq19 : (i : ShelfModel.Sample) → { l : List (qq13 (qq18.run i) × Bool) // List.length l ≤ qq15 (qq18.run i) }) (qq20 : Rep qq18.stage q qq19) => have qq21 := (Transfer.Prog.models_push _ (fun
                                    (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ q _ qq19 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                    (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq12 _ _ J qq13 qq14 qq18)) (@Rep.reidx qq12 _ _ n qq15 qq16 qq18)) qq20 :); have qq22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
                                    List.length ρ.2.val) _ (fixed ℕ) _ qq21 (@Transfer.tr_std qq18.stage Type ℕ) :); (Transfer.doneBase qq18.stage _ qq22 :) :); (Transfer.discharge _ _ (Path n J) _ _ qq17 qq23 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq12 Type ℕ) qq24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq12 (Type 1) Type) qq26 :)
                                  have qq60 := fun (qq1 : ShelfModel.Stage) => have qq58 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 J qq2) => have qq56 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 n qq4) =>
                                    have qq6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push qq1 _ _ _ _ n _ qq4
                                    (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ J _ qq2 (@Transfer.Prog.models_empty qq1) qq3) qq5) :); have qq55 := (fun (qq7 : Reidx qq1)
                                    (qq8 : (i : ShelfModel.Sample) → { l : List (qq2 (qq7.run i) × Bool) // List.length l ≤ qq4 (qq7.run i) }) (qq9 : Rep qq7.stage q qq8) => have qq29 := (Transfer.Prog.models_push _ (fun
                                    (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ q _ qq8 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                    (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty qq7.stage) (@Rep.reidx qq1 _ _ J qq2 qq3 qq7)) (@Rep.reidx qq1 _ _ n qq4 qq5 qq7)) qq9 :); have qq30 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (Transfer.doneClose _ _ qq28) _ qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len q) _ (fun i => List.length (qq8 i).val) (@Transfer.Prog.models_empty qq7.stage) qq30 :);
                                    have qq32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq31 (@Transfer.tr_std qq7.stage ℕ 1) :); have qq33 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (@instAddHy._proof_1 ℕ instAddNat (len q) 1) _ qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len q + 1) _ (fun i => List.length (qq8 i).val + 1)
                                    (@Transfer.Prog.models_empty qq7.stage) qq33 :); have qq53 := (fun (qq10 : ShelfModel.Sample → ℕ) (qq11 : Rep qq7.stage t qq10) => have qq35 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                    (fixed ℕ) _ t _ qq10 (@Transfer.Prog.models_empty qq7.stage) qq11 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq35 (@Transfer.tr_std qq7.stage ℕ 1) :);
                                    have qq37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ qq36 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i =>
                                    qq10 i + 1) qq34 qq37 :); have qq39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq38 :); have qq52 := (fun (qq40 : Reidx qq7.stage) (qq41 : ∀ (i : ShelfModel.Sample), List.length (qq8
                                    (qq40.run i)).val + 1 < qq10 (qq40.run i) + 1) => have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => qq2 (qq7.run (qq40.run i)))
                                    (@Transfer.Prog.models_empty qq40.stage) (Rep.reidx (Rep.reidx qq3 qq7) qq40) :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq4 (qq7.run (qq40.run i))) qq42
                                    (Rep.reidx (Rep.reidx qq5 qq7) qq40) :); have qq44 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ q _
                                    (fun i => qq8 (qq40.run i)) qq43 (@Rep.reidx _ _ _ q qq8 qq9 qq40) :); have qq45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq28) _ qq44 :); have qq46 := (Transfer.Prog.models_push _
                                    (fun ρ => ℕ) (fixed ℕ) _ (len q) _ (fun i => List.length (qq8 (qq40.run i)).val) (@Transfer.Prog.models_empty qq40.stage) qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
                                    (fun i => qq10 (qq40.run i)) qq46 (Rep.reidx qq11 qq40) :); have qq48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq47 :); have qq50 := (fun (qq49 : ShelfModel.Sample) => qqq0 _ _
                                    (qq41 qq49) :); (Transfer.doneBase qq40.stage _ (Transfer.finish _ _ qq48 qq50) :) :); (Transfer.dischargeProof _ _ _ l _ qq39 qq52 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std qq7.stage Type ℕ) qq53 :) :); (Transfer.discharge _ _ (Path n J) _ _ qq6 qq55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq56 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq58 :)
                                  exact Transfer.doneClose _ _ qq60); rename_i qqc1 qqc0; clear n J qqc1 qqc0 r game_succ t tn m tn' nn j y hy z hz ly lz w hw a a0 ac q k u l; intro J n q t l); omega
    have un : len q+1 < n := by (suffices qqq0 : ∀ {J : Type} (n : ℕ) (q : { l : List (J × Bool) // List.length l ≤ n }) {t : ℕ}, List.length q.val < t → t < n → List.length q.val + OfNat.ofNat (nat_lit 1) < n from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have qq28 := fun (qq12 : ShelfModel.Stage) => have qq26 := (fun (qq13 : ShelfModel.Sample → Type) (qq14 : Rep qq12 J qq13) => have qq24 := (fun (qq15 : ShelfModel.Sample → ℕ) (qq16 : Rep qq12 n qq15) =>
                                      have qq17 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push qq12 _ _ _ _ n _ qq15
                                      (@Transfer.Prog.models_push qq12 (PUnit.{1}) _ _ _ J _ qq13 (@Transfer.Prog.models_empty qq12) qq14) qq16) :); have qq23 := (fun (qq18 : Reidx qq12)
                                      (qq19 : (i : ShelfModel.Sample) → { l : List (qq13 (qq18.run i) × Bool) // List.length l ≤ qq15 (qq18.run i) }) (qq20 : Rep qq18.stage q qq19) => have qq21 := (Transfer.Prog.models_push _ (fun
                                      (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ q _ qq19 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                      (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq12 _ _ J qq13 qq14 qq18)) (@Rep.reidx qq12 _ _ n qq15 qq16 qq18)) qq20 :); have qq22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
                                      List.length ρ.2.val) _ (fixed ℕ) _ qq21 (@Transfer.tr_std qq18.stage Type ℕ) :); (Transfer.doneBase qq18.stage _ qq22 :) :); (Transfer.discharge _ _ (Path n J) _ _ qq17 qq23 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq12 Type ℕ) qq24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq12 (Type 1) Type) qq26 :)
                                    have qq65 := fun (qq1 : ShelfModel.Stage) => have qq63 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 J qq2) => have qq61 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 n qq4) =>
                                      have qq6 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push qq1 _ _ _ _ n _ qq4
                                      (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ J _ qq2 (@Transfer.Prog.models_empty qq1) qq3) qq5) :); have qq60 := (fun (qq7 : Reidx qq1)
                                      (qq8 : (i : ShelfModel.Sample) → { l : List (qq2 (qq7.run i) × Bool) // List.length l ≤ qq4 (qq7.run i) }) (qq9 : Rep qq7.stage q qq8) => have qq29 := (Transfer.Prog.models_push _ (fun
                                      (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ q _ qq8 (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
                                      (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty qq7.stage) (@Rep.reidx qq1 _ _ J qq2 qq3 qq7)) (@Rep.reidx qq1 _ _ n qq4 qq5 qq7)) qq9 :); have qq30 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (Transfer.doneClose _ _ qq28) _ qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len q) _ (fun i => List.length (qq8 i).val) (@Transfer.Prog.models_empty qq7.stage) qq30 :);
                                      have qq58 := (fun (qq10 : ShelfModel.Sample → ℕ) (qq11 : Rep qq7.stage t qq10) => have qq32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ qq10 qq31 qq11 :);
                                      have qq33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq32 :); have qq57 := (fun (qq34 : Reidx qq7.stage) (qq35 : ∀ (i : ShelfModel.Sample), List.length (qq8 (qq34.run i)).val < qq10
                                      (qq34.run i)) => have qq36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => qq10 (qq34.run i)) (@Transfer.Prog.models_empty qq34.stage) (Rep.reidx qq11 qq34) :);
                                      have qq37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq4 (qq7.run (qq34.run i))) qq36 (Rep.reidx (Rep.reidx qq5 qq7) qq34) :); have qq38 := (Transfer.Prog.tr_readProp _
                                      (fun ρ => ρ.1.2 < ρ.2) _ _ qq37 :); have qq56 := (fun (qq39 : Reidx qq34.stage) (qq40 : ∀ (i : ShelfModel.Sample), qq10 (qq34.run (qq39.run i)) < qq4 (qq7.run (qq34.run (qq39.run i)))) =>
                                      have qq41 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq7) qq34) qq39 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => qq2 (qq7.run (qq34.run
                                      (qq39.run i)))) (@Transfer.Prog.models_empty qq39.stage) qq41 :); have qq43 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq7) qq34) qq39 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                      (fixed ℕ) _ n _ (fun i => qq4 (qq7.run (qq34.run (qq39.run i)))) qq42 qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                                      { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ q _ (fun i => qq8 (qq34.run (qq39.run i))) qq44 (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq8 qq9 qq34) qq39) :);
                                      have qq46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq28) _ qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len q) _ (fun i => List.length (qq8 (qq34.run
                                      (qq39.run i))).val) (@Transfer.Prog.models_empty qq39.stage) qq46 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq47 (@Transfer.tr_std qq39.stage ℕ 1) :);
                                      have qq49 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (len q) 1) _ qq48 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len q + 1) _ (fun i =>
                                      List.length (qq8 (qq34.run (qq39.run i))).val + 1) (@Transfer.Prog.models_empty qq39.stage) qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq4 (qq7.run
                                      (qq34.run (qq39.run i)))) qq50 qq43 :); have qq52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq51 :); have qq54 := (fun (qq53 : ShelfModel.Sample) => qqq0 _ _ (qq35 (qq39.run qq53))
                                      (qq40 qq53) :); (Transfer.doneBase qq39.stage _ (Transfer.finish _ _ qq52 qq54) :) :); (Transfer.dischargeProof _ _ _ tn _ qq38 qq56 :) :); (Transfer.dischargeProof _ _ _ lt _ qq33 qq57 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq7.stage Type ℕ) qq58 :) :); (Transfer.discharge _ _ (Path n J) _ _ qq6 qq60 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                      (@Transfer.tr_std qq1 Type ℕ) qq61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq63 :)
                                    exact Transfer.doneClose _ _ qq65); rename_i qqc1 qqc0; clear n J qqc1 qqc0 r game_succ t tn m tn' nn j y hy z hz ly lz w hw a a0 ac q k u l lt; intro J n q t lt tn); omega
    have cs k' b' : len (snoc q k' b') < n := len_snoc u k' b' ▸ un
    simp only [snoc_cons un,ac u,ac (cs _ _)]
    exact ⟨(hw k b).sum _ lt,(hw k b).fork _ lt⟩

theorem game_mono (lX : Legal X) (t : ℕˢ) (i k : I)
    (h : ∀ p : Path n J, len p = t → X (target r p i) ≤ X (target r p k)) :
    game n r X t i ≤ game n r X t k := by
  rw [←leAt_top]
  intro x a; rw [mem_game n r X lX] at a ⊢
  obtain ⟨y,w⟩ := a
  exact ⟨y,w.lic,w.nil,fun p l => h p l (w.leaf p l),w.sum,w.fork⟩

set_option maxRecDepth 100000 in
theorem game_stable (lX : Legal X) (t : ℕˢ) (i : I) (g : V ⟶ₕ V)
    (h : ∀ j, g.image (X j) ≤ X j) :
    g.image (game n r X t i) ≤ game n r X t i := by
  simp only [Hom.image_le] at h ⊢
  rw [←leAt_top]
  intro x a; rw [Hom.mem_preimage]
  rw [mem_game n r X lX] at a ⊢
  obtain ⟨y,w⟩ := a
  have ly := w.lic
  refine ⟨fun p => g (y p),by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J_1) (legal_auto V J_1)) (legal_auto V J_1)) (legal_auto g J_1)) (Plot.app (ly J_1) a),congrArg _ w.nil,?_,?_,?_⟩
  · exact fun p l => Hom.mem_preimage.mp (h _ (w.leaf p l))
  · intro p l; rw [←g.apply_sum (hx := by (set_option backward.isDefEq.respectTransparency false in
                                           let q12 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
                                           let q23 := fun (ρ : Sigma q12) => ρ.1.1.2
                                           exact fun (q1 : Probe) => have q43 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El J) (q5 : Plot q4) => have q38 := (fun (q6 : NSA.Obj.El q2.obj) =>
                                             have q37 := (fun (q7 : ShelfModel.Stage) => have q35 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q7 J q8) => have q33 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q7 n q10) =>
                                             have q13 := (Transfer.Prog.rep_readType _ q12 _ _ (@Transfer.Prog.models_push q7 _ _ _ _ n _ q10 (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ J _ q8
                                             (@Transfer.Prog.models_empty q7) q9) q11) :); have q32 := (fun (q14 : Reidx q7) (q15 : (i : ShelfModel.Sample) → { l : List (q8 (q14.run i) × Bool) // List.length l ≤ q10 (q14.run i) })
                                             (q16 : Rep q14.stage p q15) => have q30 := (fun (q17 : Reidx q14.stage) (q18 : (i : ShelfModel.Sample) → (fun i => q8 (q14.run i)) (q17.run i)) (q19 : Rep q17.stage (q4 q6) q18) =>
                                             have q22 := (Transfer.Prog.models_push _ q12 (Path n J) _ p _ (fun i => q15 (q17.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                                             (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q9 q14) q17)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q7 _ _ n q10 q11 q14) q17)) (@Rep.reidx _ _ _ p q15 q16 q17) :);
                                             have q24 := (Transfer.Prog.models_push _ q23 J _ (q4 q6) _ q18 q22 q19 :); have q26 := (Transfer.Prog.rep_readType _ q12 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q9 q14) q17)) (@Rep.reidx _ _ _ n _
                                             (@Rep.reidx q7 _ _ n q10 q11 q14) q17)) :); have q28 := (fun (q20 : ShelfModel.Sample → Bool) (q21 : Rep q17.stage lft q20) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Bool)
                                             (fixed Bool) _ lft _ q20 q24 q21 :); have q27 := (Transfer.Prog.fits _ (fun (ρ : (_ : Sigma q23) × Bool) => { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun ρ =>
                                             if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨ρ.1.1.2.val ++ [(ρ.1.2, ρ.2)], snoc._proof_1 ρ h⟩ else ρ.1.1.2) _ (Path n J) _ q25 q26 :); (Transfer.doneBase q17.stage _ q27 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type Bool) q28 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q9 q14) q30 :) :); (Transfer.discharge _ _
                                             (Path n J) _ _ q13 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℕ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) Type) q35 :) :);
                                             (Transfer.doneClose _ _ q37 :) :); have q39 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) q12 (Path n J) (Transfer.Prog.push
                                             ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) p) q2 :); have q40 := (@legal_auto _ _ _
                                             (NSA.instAllLegalEl (fixed Bool)) lft q2 :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => Bool) (Transfer.Prog.plot_push _ q23 q39 q5) q40 :); (@Plot.app _ _ _ _ _ _ _ _ (ly q2) (fun i =>
                                             snoc p (q4 i) lft) (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q41) :) :); (@plot_fun q1 (fun i => NSA.Obj.El J) (fun i x => El V ⊤) (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)) (fun i =>
                                                                                                                         instLawElInternalSpaceDyn J) (fun i x => instLawElWitnessPinSpace) (fun i j => y (snoc p j lft)) q43 :))),w.sum p l]
  · exact fun p l j => congrArg _ (w.fork p l j)

def single (j : J) (p : Path n J) : Prop := Transfer.Prog.readProp ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) (fun
  (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) => ∀ x ∈ (delta% (delta% ρ.1).2).val, (delta% x.1) = (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) (fun
  (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) => (delta% (delta% (delta% ρ.1).1).2)) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun
  (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List ((delta% (delta% ρ.1).2) × Bool) // List.length l ≤ (delta% ρ.2) }) (Path n J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) n) p) j)

theorem game_full [Nonempty J] (lX : Legal X) (t : ℕˢ) (tn : t ≤ n) (i : I)
    (h : ∀ p : Path n J, len p = t → X (target r p i) = ⊤) :
    game n r X t i = ⊤ := by
  rw [eq_top_iff, ←leAt_top]
  intro x _
  let j : J := Classical.ofNonempty
  have e (p : Path n J) (l : len p < t) k b : single n j (snoc p k b) ↔ single n j p ∧ k = j := by
    have u := l.trans_le tn
    generalize j = s
    (suffices q0 : ∀ {x27 : Type}, ∀ (x28 : ℕ), ∀ (x29 : { l : List (x27 × Bool) // List.length l ≤ x28 }), (@LT.lt ℕ Nat.instPreorder.toLT (List.length x29.val) x28) → ∀ (k : x27) (b : Bool)
       (s : x27), (∀ x ∈ (if h : List.length x29.val < x28 then ⟨x29.val ++ [(k, b)], snoc._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x27⟩, x28⟩, x29⟩, k⟩, b⟩ h⟩ else x29).val, x.1 = s) ↔ (∀ x ∈ x29.val, x.1 = s) ∧ k = s from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }
        let q11 := Path n J
        have q28 := fun (q12 : ShelfModel.Stage) => have q26 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 J q13) => have q24 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12 n q15) =>
          have q17 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q12 _ _ _ _ n _ q15 (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ J _ q13 (@Transfer.Prog.models_empty q12) q14) q16) :); have q23 := (fun
          (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → { l : List (q13 (q18.run i) × Bool) // List.length l ≤ q15 (q18.run i) }) (q20 : Rep q18.stage p q19) => have q21 := (Transfer.Prog.models_push _ q6 q11 _ p _ q19
          (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q12 _ _ J q13 q14 q18)) (@Rep.reidx q12 _ _ n q15 q16 q18)) q20 :);
          have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => List.length ρ.2.val) _ (fixed ℕ) _ q21 (@Transfer.tr_std q18.stage Type ℕ) :); (Transfer.doneBase q18.stage _ q22 :) :); (Transfer.discharge _ _ q11 _ _ q17 q23 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q26 :)
        let q63 := fun (ρ : Sigma q6) => ρ.1.1.2
        have q77 := fun (q48 : ShelfModel.Stage) => have q75 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q48 J q49) => have q73 := (fun (q51 : ShelfModel.Sample → ℕ) (q52 : Rep q48 n q51) =>
          have q53 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push q48 _ _ _ _ n _ q51 (@Transfer.Prog.models_push q48 (PUnit.{1}) _ _ _ J _ q49 (@Transfer.Prog.models_empty q48) q50) q52) :); have q72 := (fun
          (q54 : Reidx q48) (q55 : (i : ShelfModel.Sample) → { l : List (q49 (q54.run i) × Bool) // List.length l ≤ q51 (q54.run i) }) (q56 : Rep q54.stage p q55) => have q70 := (fun (q57 : Reidx q54.stage)
          (q58 : (i : ShelfModel.Sample) → (fun i => q49 (q54.run i)) (q57.run i)) (q59 : Rep q57.stage k q58) => have q62 := (Transfer.Prog.models_push _ q6 q11 _ p _ (fun i => q55 (q57.run i)) (@Transfer.Prog.models_push _ _ _ _ _ n _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q50 q54) q57)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q48 _ _ n q51 q52 q54) q57))
          (@Rep.reidx _ q11 _ p q55 q56 q57) :); have q64 := (Transfer.Prog.models_push _ q63 J _ k _ q58 q62 q59 :); have q66 := (Transfer.Prog.rep_readType _ q6 _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q50 q54) q57)) (@Rep.reidx _ _ _ n _ (@Rep.reidx q48 _ _ n q51 q52 q54) q57)) :); have q68 := (fun (q60 : ShelfModel.Sample → Bool)
          (q61 : Rep q57.stage b q60) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ q60 q64 q61 :); have q67 := (Transfer.Prog.fits _ (fun (ρ : (_ : Sigma q63) × Bool) =>
          { l : List (ρ.1.1.1.1.2 × Bool) // List.length l ≤ ρ.1.1.1.2 }) (fun ρ => if h : List.length ρ.1.1.2.val < ρ.1.1.1.2 then ⟨ρ.1.1.2.val ++ [(ρ.1.2, ρ.2)], snoc._proof_1 ρ h⟩ else ρ.1.1.2) _ q11 _ q65 q66 :);
          (Transfer.doneBase q57.stage _ q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57.stage Type Bool) q68 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q50 q54) q70 :) :);
          (Transfer.discharge _ _ q11 _ _ q53 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type ℕ) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 1) Type) q75 :)
        have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q107 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.rep_readType _ q6 _ _
          (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q106 := (fun (q8 : Reidx q1)
          (q9 : (i : ShelfModel.Sample) → { l : List (q2 (q8.run i) × Bool) // List.length l ≤ q4 (q8.run i) }) (q10 : Rep q8.stage p q9) => have q29 := (Transfer.Prog.models_push _ q6 q11 _ p _ q9
          (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ J q2 q3 q8)) (@Rep.reidx q1 _ _ n q4 q5 q8)) q10 :);
          have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (len p) _ (fun i => List.length (q9 i).val)
          (@Transfer.Prog.models_empty q8.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) q31 (Rep.reidx q5 q8) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q32 :); have q105 := (fun (q34 : Reidx q8.stage) (q35 : ∀ (i : ShelfModel.Sample), List.length (q9 (q34.run i)).val < q4 (q8.run (q34.run i))) => have q103 := (fun (q36 : Reidx q34.stage)
          (q37 : (i : ShelfModel.Sample) → q2 (q8.run (q34.run (q36.run i)))) (q38 : Rep q36.stage k q37) => have q101 := (fun (q39 : ShelfModel.Sample → Bool) (q40 : Rep q36.stage b q39) => have q99 := (fun (q41 : Reidx q36.stage)
          (q42 : (i : ShelfModel.Sample) → q2 (q8.run (q34.run (q36.run (q41.run i))))) (q43 : Rep q41.stage s q42) => have q44 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q8) q34) q36) q41 :); have q45 := (Rep.reidx (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q8) q34) q36) q41 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q8.run (q34.run (q36.run (q41.run i)))))
          (@Transfer.Prog.models_empty q41.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run (q34.run (q36.run (q41.run i))))) q46 q44 :);
          have q78 := (Transfer.Prog.models_push _ q6 q11 _ p _ (fun i => q9 (q34.run (q36.run (q41.run i)))) q47 (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p q9 q10 q34) q36) q41) :);
          have q79 := (Transfer.Prog.models_push _ q63 J _ k _ (fun i => q37 (q41.run i)) q78 (Rep.reidx q38 q41) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ b _ (fun i => q39 (q41.run i)) q79
          (Rep.reidx q40 q41) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q80 :); have q89 := (fun (q82 : ShelfModel.Sample) (q83 : List.length (q9 (q34.run (q36.run (q41.run q82)))).val < q4 (q8.run
          (q34.run (q36.run (q41.run q82))))) => have q84 := (@List.length_append (Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q63) (Sigma.fst
          (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82))))))) × Bool) (Subtype.val
          (p := fun (l : List (Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun
          (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4
          (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82))))))) × Bool)) => List.length l ≤ Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst
          (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82)))))))
          (Sigma.snd (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ)
          (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39
          (q41.run q82))))))) ([(Sigma.snd (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ)
          (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39
          (q41.run q82)))), Sigma.snd (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82))))]) :);
          have q85 := (@congrArg _ ℕ _ _ (HAdd.hAdd (List.length (α := Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun
          (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2
          (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82))))))) × Bool) (Subtype.val (p := fun (l : List
          (Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) =>
          Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run
          (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82))))))) × Bool)) => List.length l ≤ Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst
          (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82))))))) (Sigma.snd
          (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39
          (q41.run q82))))))))) (@zero_add ℕ Nat.instAddMonoid.toAddZeroClass 1) :); have q86 := (@congrArg _ (ℕ → Prop) _ _ LE.le (Eq.trans q84 q85) :); have q87 := (congrFun' q86 (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ)
          (Sigma.fst (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ)
          (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39
          (q41.run q82))))))) :); have q88 := (@Order.add_one_le_iff _ (List.length (α := Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q63)
          (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82))))))) × Bool) (Subtype.val
          (p := fun (l : List (Sigma.snd (β := fun (ρ : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun
          (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4
          (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82))))))) × Bool)) => List.length l ≤ Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst
          (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82)))))))
          (Sigma.snd (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ)
          (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39
          (q41.run q82)))))))) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.fst (β := q6) (Sigma.fst (β := q63) (Sigma.fst (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk (β := fun (ρ : Sigma q63) => Bool) (Sigma.mk
          (β := q63) (Sigma.mk (β := q6) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (q2 (q8.run (q34.run (q36.run (q41.run q82)))))) (q4 (q8.run (q34.run (q36.run
          (q41.run q82)))))) (q9 (q34.run (q36.run (q41.run q82))))) (q37 (q41.run q82))) (q39 (q41.run q82))))))) _ _ _ _ Nat.instNoMaxOrder :); (Eq.mpr (id (Eq.trans q87 (propext q88))) q83 :) :);
          have q90 := (@Transfer.Prog.models_push q41.stage ((_ : (_ : PUnit.{1}) × Type) × ℕ) q6 q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty J) n) (snoc p k b) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q34.run (q36.run (q41.run i))))⟩, q4 (q8.run (q34.run (q36.run (q41.run i))))⟩) (fun i => if h : List.length (q9 (q34.run
          (q36.run (q41.run i)))).val < q4 (q8.run (q34.run (q36.run (q41.run i)))) then ⟨(q9 (q34.run (q36.run (q41.run i)))).val ++ [(q37 (q41.run i), q39 (q41.run i))], q89 i h⟩ else q9 (q34.run (q36.run (q41.run i)))) q47 q81 :);
          have q91 := (Transfer.Prog.models_push _ q63 J _ s _ q42 q90 q43 :); have q92 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ x ∈ ρ.1.2.val, x.1 = ρ.2) _ _ q91 :); have q93 := (Transfer.tr_and (single n s p) _ _ _
          (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ q63 J _ s _ q42 q78 q43)) (@Transfer.tr_eq _ J _ k s _ q42 (Rep.reidx q38 q41) q43) :); have q94 := (Transfer.tr_iff (single n s (snoc p k b)) _ _ _ q92 q93 :);
          have q97 := (fun (q95 : ShelfModel.Sample) => q0 _ _ (q35 (q36.run (q41.run q95))) (q37 (q41.run q95)) (q39 (q41.run q95)) (q42 q95) :); (Transfer.doneBase q41.stage _ (Transfer.finish _ _ q94 q97) :) :);
          (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q34) q36) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage Type Bool) q101 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
          (Rep.reidx q3 q8) q34) q103 :) :); (Transfer.dischargeProof _ _ _ u _ q33 q105 :) :); (Transfer.discharge _ _ q11 _ _ q7 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q107 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q109 :)
        exact Transfer.doneClose _ _ q111); rename_i qc3 qc2 qc1 _; clear n J qc3 qc2 r game_full qc1 tn h j p l k b u s; intro J n p u k b s)
    simp [u,or_imp,forall_and]
  rw [mem_game n r X lX]
  refine ⟨fun p => if single n j p then x else 0,by exact fun I => plot_fun (α := fun i => NSA.Obj.El (Path n J)) (β := fun i x => El V ⊤) fun J_1 r x_1 a => plot_ite (α := fun i => El V ⊤) (c := fun i => single n j (x_1 i))
                                                      (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) × ρ.1.1.2) (fun ρ =>
                                                      ∀ (x : ρ.1.1.1.2 × Bool), Membership.mem (γ := List (ρ.1.1.1.2 × Bool)) (↑ρ.1.2) x → x.1 = ρ.2) (Transfer.Prog.plot_push
                                                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
                                                      { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                      (GermKit.U.standard Type) Transfer.Prog.empty J) n) J_1) a) (legal_auto j J_1))) (legal_auto x J_1) (legal_auto 0 J_1),if_pos ?_,?_,?_,?_⟩
  · generalize j = s; (suffices q0 : ∀ {J : Type} (n : ℕ) (s : J) (x : J × Bool), Membership.mem (γ := List (J × Bool)) (Subtype.val (p := fun (l : List (J × Bool)) => List.length l ≤ n) ⟨[], nil._proof_1 (Sigma.mk (β := fun
                         (ρ : (_ : PUnit.{1}) × Type) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit J) n)⟩) x → x.1 = s from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q16 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
                          have q17 := fun {q15 : ℕ} => eq_true (@zero_le _ _ _ q16 q15)
                          have q25 := fun (q9 : ShelfModel.Stage) => have q23 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q9 J q10) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q10
                            (@Transfer.Prog.models_empty q9) q11 :); have q21 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9 n q12) => have q14 := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                            { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) _ _ (@Transfer.Prog.models_push q9 _ _ _ _ n _ q12 (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ J _ q10 (@Transfer.Prog.models_empty q9) q11) q13) :);
                            have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q12 q18 q13 :); have q20 := (Transfer.Prog.fits _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
                            { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (fun ρ => ⟨[], of_eq_true q17⟩) _ (Path n J) _ q19 q14 :); (Transfer.doneBase q9 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _
                            (@Transfer.tr_std q9 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 1) Type) q23 :)
                          have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q33 := (fun (q6 : Reidx q1)
                            (q7 : (i : ShelfModel.Sample) → q2 (q6.run i)) (q8 : Rep q6.stage s q7) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q6)) (@Rep.reidx q1 _ _ n q4 q5 q6)) :); have q27 := (Transfer.Prog.models_push _ (fun
                            (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => { l : List (ρ.1.2 × Bool) // List.length l ≤ ρ.2 }) (Path n J) _ nil _ (fun i => ⟨[], of_eq_true q17⟩) (@Transfer.Prog.models_push _ _ _ _ _ n _ _
                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q6)) (@Rep.reidx q1 _ _ n q4 q5 q6)) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.1.2) J _ s _ q7 q27 q8 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ x ∈ ρ.1.2.val, x.1 = ρ.2) _ _ q28 :); have q31 := (fun (q30 : ShelfModel.Sample) => @q0 (q2 (q6.run q30)) (q4 (q6.run q30))
                            (q7 q30) :); (Transfer.doneBase q6.stage _ (Transfer.finish (single n s nil) _ q29 q31) :) :); (Transfer.discharge _ _ _ _ _ q3 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
                            (@Transfer.tr_std q1 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q36 :)
                          exact Transfer.doneClose _ _ q38); rename_i qc3 qc2 qc1 _; clear n J qc3 qc2 r game_full qc1 tn h j e s; intro J n s); simp
  · intro p l; simp [h p l]
  · intro p l; simp only [e p l]
    rw [El.sum_eq_single j]; simp
    intro k ne; simp [ne]
  · intro p l k; simp only [e p l]

end Tree
end OAI.NumberTheory.EllipticRank.SAM
