-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Clean
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Minimum
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Encode
public import OAI.NumberTheory.EllipticRank.XTR.FirstSpec

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

variable {I : NSA.Obj.{0}} {n : ℤˢ}
open BraidAux

theorem chart [shelf.Small I] (idc : V.IDC iterCap) (gap : G < H)
    (live : ¬ ledgerD.Tiny O.dim.val)
    {x : I → ℤˢ → V.Sector} (leg : Legal x) (mn : FitsZ ledgerD n)
    (r : ∀ i, v.Ready n (x i)) (c : ∀ i, v.clean (x i)) :
    ∃ tokens : V.Sector → Prop, tokens v.south ∧ (∀ i j, tokens (x i j)) ∧
      Nonempty (v.Plateau tokens) := by
  by_cases h : Nonempty I
  · let tile (p : I ×ᵢ ZSeg 0 (n+1)) := x (ifst p) (ZSeg.val (isnd p))
    have b : FitsZ shelf (n+1) :=
      (mn.add ⟨zero_le_one,by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                          let q4 := Tropic.Step.one q3
                                          let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                          let q7 := Q 510000000
                                          have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _))
                                            (Tropic.Step.of_zero q3 q7 true q6)
                                          have q10 := Tropic.Step.cmp_link q3 (Scale.v ledgerD) q7 q4 (@And.right _ _ (@QS_cmp _)) q9
                                          have q12 := fun (q1 : ¬Scale.Mod ledgerD 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _
                                            (Tropic.Mag.zero q3 q5 (Scale.v ledgerD)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                                          exact Classical.byContradiction q12)⟩).mono (by unfold ledgerD; (set_option backward.isDefEq.respectTransparency false in
                                                                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                           let q5 := Q 510000000
                                                                                                           let q6 := Tropic.Step.zero q4
                                                                                                           have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5)
                                                                                                             (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                                                                           let q9 := Tropic.Step.one q4
                                                                                                           have q10 := Tropic.Step.cmp_link q4 (Scale.v (QS 510000000)) q5 q9 (@And.right _ _ (@QS_cmp _)) q8
                                                                                                           let q11 := Cloud 685000000
                                                                                                           have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => Q 1000000000000)
                                                                                                                                                 (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) (Tropic.fork q4 3 (fun h =>
                                                                                                             q11) fun h => Scale.v (QS 510000000))) }) 2 (Tropic.Step.cost q4 (Q 1000000000000)) 7 rfl rfl
                                                                                                           have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 (Q 1000000000000)) (Scale.v shelf))
                                                                                                           have q14 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                                                                           have q15 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 1000000000000 rfl
                                                                                                           have q16 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 1000000000000) q9) (@Iff.refl _) (Q_gap q15)
                                                                                                           have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => Q 1000000000000)
                                                                                                                                                 (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) (Tropic.fork q4 3 (fun h =>
                                                                                                             q11) fun h => Scale.v (QS 510000000))) }) 1 (Q 1000000000000) 7 rfl rfl
                                                                                                           have q18 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 (Q 1000000000000)) (Scale.v shelf))
                                                                                                           have q19 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q17 _ _ q12 (Tropic.Step.cost_lb q4 (Q 1000000000000))
                                                                                                             (Tropic.Step.cmp_z _ _ _ _ q16) q18
                                                                                                           have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q12 q14) _ q19
                                                                                                           have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                                                                                                             (@Tropic.spot_intro q4 _ 0 q9 7 rfl rfl))) _ q20
                                                                                                           have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => Q 1000000000000)
                                                                                                                                                 (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) (Tropic.fork q4 3 (fun h =>
                                                                                                             q11) fun h => Scale.v (QS 510000000))) }) 0 q9 7 rfl rfl
                                                                                                           have q23 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => Q 1000000000000)
                                                                                                                                              (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) (Tropic.fork q4 3 (fun h =>
                                                                                                             q11) fun h => Scale.v (QS 510000000))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 7 1))))))) 7 rfl rfl
                                                                                                           have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q17 q16 q10 _ q21 q23
                                                                                                           have q25 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 1000000000000) q11 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
                                                                                                           have q28 := fun (q26 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11)
                                                                                                             (Tropic.Op.ltNot q4 q6 q11) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q4 q11 true q26)
                                                                                                           have q29 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q11 7 rfl rfl) _ _ q22 (@And.left _ _ shelf_cmp) q28
                                                                                                             (@Tropic.Mag.rightMark q4 _ _ _ q13)
                                                                                                           have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q4 _ 3 q11 7 rfl rfl) q25 q10 _ q29
                                                                                                             (@Tropic.checked q4 _ _ 7 rfl rfl)
                                                                                                           have q33 := fun (q1 : ¬QS 510000000 ≤ shelf) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _
                                                                                                             (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) q1 q10 _ (@Tropic.Mag.weak q4 _ _ q5 _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) q9 _ q22
                                                                                                             (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_z q4 _ _ q9 q1) (@Tropic.Mag.leftMark q4 _ q5 _ (Tropic.Mag.leftMark _ _ _ _ q13)))
                                                                                                             (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q32 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q30) q31 :);
                                                                                                             (Tropic.Mag.finish _ _ q32 :)
                                                                                                           exact Classical.byContradiction q33))
    have := b.seg
    have mem i j (l : 0 ≤ j) (u : j ≤ n+1) : x i j ∈ Set.range tile :=
      ⟨ipair i (ZSeg.mk j l u), by simp [tile]⟩
    obtain ⟨i⟩ := h
    have s := mem i _ b.nn le_rfl
    have t := mem i _ le_rfl b.nn
    rw [(r i).above (by linarith)] at s
    rw [(r i).below le_rfl] at t
    refine ⟨(· ∈ Set.range tile),s, fun i j => ?_,
      v.plateau idc gap live (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (leg J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                                   (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 (n + 1))) J) ‹Plot x_1›))) (Transfer.Prog.plot_read
        ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push
        ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) (n + 1)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
        (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 (n + 1))) J) ‹Plot x_1›))))) (fun _ => c _ _) t s⟩
    rcases le_total j 0 with l | l
    · rw [(r i).below l]; exact t
    rcases le_total j (n+1) with u | u
    · exact mem i j l u
    rw [(r i).above (by linarith)]; exact s
  · let tile (b : Bit) := if b = off then v.south else v.north
    have s : v.south ∈ Set.range tile := ⟨off,if_pos rfl⟩
    refine ⟨(· ∈ Set.range tile),s, fun i => (h ⟨i⟩).elim,
      v.plateau idc gap live (by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto Bit J)) ‹Plot x›) (legal_auto off J)) (legal_auto v.south J) (legal_auto v.north J)) ?_
        ⟨on,if_neg (by (suffices q0 : ¬true = false from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                           have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                           have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ on off _ _ q1 q2)
                           exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide)⟩ s⟩
    intro b; unfold tile; split
    · exact v.tight_south
    · exact v.tight_north

theorem carry [shelf.Small I] (idc : V.IDC iterCap) (gap : G < H)
    (live : ¬ ledgerD.Tiny O.dim.val)
    {X : I → O.Flag} (leg : Legal X) (mn : FitsZ ledgerD n)
    {a : ℤˢ} (ma : H.Mod a) (b : ∀ i, (X i).ZOn a (a+n)) :
    ∃ (w : v.Window) (Y : I → w.obj.Flag), 0 < w.obj.dim ∧ Legal Y ∧
      (∀ i, (Y i).ZOn a (a+n)) ∧
      (∀ i t, w.Live ((Y i).cut t)) ∧
      ∀ T, locPrice ≤ T → T ≤ locTier → FlagTransfer T (Q 0) X Y := by
  have := Scale.Small.testable shelf I
  obtain ⟨x,lx,d⟩ := v.encode (mn.mono v.coarse) leg b
  obtain ⟨tokens,s,tx,⟨p⟩⟩ := v.chart idc gap live lx mn
    (fun i => (d i).ready) (fun i => (d i).clean)
  have step i : Flag.StepCuts (fun j => p.image (x i (j-a))) a (a+n) :=
    { anti := fun _ _ e => p.image_mono ((d i).ready.anti (by linarith))
      full := by rw [(d i).ready.below (by linarith),p.image_north]
      empty := fun _ _ => by rw [(d i).ready.above (by linarith),p.image_south] }
  have mb : H.Mod (a+n : ℤˢ) := by
    push_cast; (set_option backward.isDefEq.respectTransparency false in
                let q2 : (Hy ℝ) := hintCast a + hintCast n
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Q 510000000
                have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
                let q9 := Tropic.Step.one q5
                have q10 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                let q12 := Tropic.Step.two q5
                let q13 := Tropic.Step.cost q5 (Scale.v G)
                let q14 := Tropic.Step.cost q5 (Scale.v ledgerD)
                have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                let q16 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v G) (Tropic.fork q5 3 (fun h => q14) fun h =>
                                                   Scale.v ledgerD))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q2) (Tropic.fork q5 6 (fun h => hintCast n) fun h => 2)) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 2 (Scale.v ledgerD))
                  (Tropic.fork q5 9 (fun h => hintCast a) fun h => Tropic.Op.sub q5 2 (Scale.v G)))) }
                have q17 := Tropic.spot_intro q5 q16 9 (hintCast a) 11 rfl rfl
                have q18 := Tropic.spot_intro q5 q16 6 (hintCast n) 11 rfl rfl
                have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ (Tropic.spot_intro q5 q16 5 q2 11 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
                have q20 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q19)
                have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl)
                have q32 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q31)
                have q33 := Tropic.spot_intro q5 q16 4 (Scale.v ledgerD) 11 rfl rfl
                have q35 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.rscale q5 q16 _ _ (@Tropic.spot_intro q5 q16 7 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) 1 2
                  (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 8 _ 11 rfl rfl) _ _ q33 _ _ (@Tropic.spot_intro q5 q16 7 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                have q36 := Tropic.spot_intro q5 q16 8 (Tropic.Op.sub q5 2 (Scale.v ledgerD)) 11 rfl rfl
                have q37 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v ledgerD))) (Tropic.Op.leSub q5 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
                have q40 := fun (q34 : ¬Tropic.Promo q5 true q9 (Scale.v ledgerD)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q34) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q36 q37) :); (Tropic.Lin.finish q5 q16 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                       (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot
                                                                                                       (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 1
                                                                                                       (@Tropic.checked q5 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
                have q42 := Tropic.spot_intro q5 q16 2 (Scale.v G) 11 rfl rfl
                have q47 := fun (q45 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q45)
                have q54 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q31)
                have q57 := fun (q55 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q55)
                have q70 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.rscale q5 q16 _ _ (@Tropic.spot_intro q5 q16 7 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) 1 2
                  (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 10 _ 11 rfl rfl) _ _ q42 _ _ (@Tropic.spot_intro q5 q16 7 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                have q71 := Tropic.spot_intro q5 q16 10 (Tropic.Op.sub q5 2 (Scale.v G)) 11 rfl rfl
                have q72 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v G))) (Tropic.Op.leSub q5 2 (Scale.v G)) (Scale.two_le G)
                have q75 := fun (q69 : ¬Tropic.Promo q5 true q9 (Scale.v G)) => have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q69) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q71 q72) :); (Tropic.Lin.finish q5 q16 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                        (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot
                                                                                                        (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q73) 1
                                                                                                        (@Tropic.checked q5 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                have q76 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75)
                have q77 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) (@fine G H κ C κ₂ E ledgerD V O v) (Tropic.Step.cmp_link _ q12 _ _ q76 q10) (Tropic.Mag.rootMark q5 (Scale.v H))
                have q85 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))) 11 rfl rfl
                have q87 := fun (q1 : ¬Scale.Mod H q2) => have q26 := (fun (q21 : Tropic.Cmp q5 q12 q2 (hintCast a)) => have q22 := (Tropic.Step.cmp_link _ _ _ _ q21 (Tropic.Step.cmp_z q5 (Scale.v H) q2 q9 q1) :);
                  have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) ma q22 (Tropic.Mag.rootMark q5 (Scale.v H)) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q5 q16 5 q2 11 rfl rfl) _ _ q17 q21 (Tropic.Step.cmp_z q5 (Scale.v H) q2 q9 q1) (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q2 11 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :);
                  have q29 := (fun (q11 : ¬Tropic.Cmp q5 q12 q2 (hintCast n)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q17 q26) (Tropic.Pack.spot (Nat.pow 11 6))
                  (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q11) :); (Tropic.Lin.finish q5 q16 false q2 false (Tropic.Pack.spot (Nat.pow 11 5)) (@Tropic.spot_intro q5 _ 5 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
                  (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q27) 0 (@Tropic.checked q5 q16 _ 11 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v H) q2 q9 q1) :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 (Scale.v H) q2 q9 q1) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 q2 11 rfl rfl) _ _ q18 (Classical.byContradiction q29)
                  (Tropic.Step.cmp_z q5 (Scale.v H) q2 q9 q1) (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q53 := (fun (q44 : Tropic.Cmp q5 q12 q14 q9) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q5 q16 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) q44 q47 (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q49 := (Tropic.Mag.forceMark _ _ _ _ _
                  (Tropic.spot_intro q5 q16 3 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q48) (@Tropic.checked q5 q16 _ 11 rfl rfl) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl)
                  (FitsZ.mod mn) q30 q49 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q2 11 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51)
                  (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q61 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 3 q14 11 rfl rfl) _ _ q33 (Tropic.Step.cost_ub _ _ q53) q47
                  (Tropic.Mag.rootMark q5 q12) :); have q67 := (fun (q43 : Tropic.Cmp q5 q12 q13 q9) => have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q13 11 rfl rfl) _ _
                  (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) q43 q57 (Tropic.Mag.rootMark q5 q12) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q13 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q54 _ q58)
                  (@Tropic.checked q5 q16 _ 11 rfl rfl) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) (@coarse G H κ C κ₂ E ledgerD V O v) (Tropic.Step.cmp_link _ q12 _ _ q41 q10) q59 :);
                  have q62 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) :); have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q14 11 rfl rfl) _ q62 (@Tropic.checked q5 q16 _ 11 rfl rfl) :);
                  have q64 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q14 11 rfl rfl) q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q31) _ q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q14 11 rfl rfl) q53 q10 _ q65 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :);
                  have q68 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 0 q13 11 rfl rfl) _ _ q42 (Tropic.Step.cost_ub _ _ q67) q57 (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q78 := (Tropic.Mag.plus _ _ _ _ q32 _
                  (Tropic.Mag.plus _ _ _ _ q68 _ q77) :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q13 11 rfl rfl) _ q78 (@Tropic.checked q5 q16 _ 11 rfl rfl) :);
                  have q80 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) (@coarse G H κ C κ₂ E ledgerD V O v) (Tropic.Step.cmp_link _ q12 _ _ q41 q10) q79 :); have q81 := (Tropic.Mag.weak _ _ _ q12 _ _
                  (Tropic.spot_intro q5 q16 3 q14 11 rfl rfl) _ _ q33 (Tropic.Step.cost_ub _ _ q53) q47 (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q82 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q80 _ q81) :);
                  have q83 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q14 11 rfl rfl) _ q82 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _
                  (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) (FitsZ.mod mn) q30 q83 :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q2 11 rfl rfl) q1 q10 _
                  (Tropic.Mag.plus _ _ _ _ q84 _ q51) q85 :); (Tropic.Mag.finish _ _ q86 :)
                exact Classical.byContradiction q87)
  let Y i := (step i).flag (by linarith [mn.nn]) ma mb (by exact fun I_1 => plot_fun fun J r x_1 a_1 => Plot.app (Plateau.legal_image p J) (Plot.app (Plot.app (lx J) (legal_auto i J)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)
    (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) ‹Plot x_1›) (legal_auto a J)))))
  have ly : Legal Y := by exact fun I_1 => plot_fun fun J r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.StepCuts.legal_flag J) (legal_auto (Plateau.space p) J)) (legal_auto a J))
    (legal_auto (a + n) J)) (plot_fun fun J_1 r x_2 a_2 => Plot.app (Plateau.legal_image p J_1) (Plot.app (Plot.app (lx J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
    (legal_auto Transfer.Prog.empty J_1) ‹Plot x_2›) (legal_auto a J_1)))))) (plot_proof fun i => step (x_1 i))) (plot_proof fun i => le_of_not_gt fun a_2 => Mathlib.Tactic.Linarith.lt_irrefl (Eq.mp (congrArg (fun _a => _a < 0)
    (Mathlib.Tactic.Ring.of_eq (Mathlib.Tactic.Ring.Common.add_congr (Mathlib.Tactic.Ring.Common.sub_congr (Mathlib.Tactic.Ring.Common.add_congr (Mathlib.Tactic.Ring.Common.atom_pf a rfl (Eq.mpr (id (congrArg (fun _a =>
    a ^ Nat.rawCast 1 * Nat.rawCast 1 = a ^ Nat.rawCast 1 * _a) (Eq.symm rfl))) (Eq.refl (a ^ Nat.rawCast 1 * Nat.rawCast 1)))) (Mathlib.Tactic.Ring.Common.atom_pf n rfl (Eq.mpr (id (congrArg (fun _a =>
    n ^ Nat.rawCast 1 * Nat.rawCast 1 = n ^ Nat.rawCast 1 * _a) (Eq.symm rfl))) (Eq.refl (n ^ Nat.rawCast 1 * Nat.rawCast 1)))) (Mathlib.Tactic.Ring.Common.add_pf_add_lt (a ^ Nat.rawCast 1 * Nat.rawCast 1)
    (Mathlib.Tactic.Ring.Common.add_pf_zero_add (n ^ Nat.rawCast 1 * Nat.rawCast 1 + 0)))) (Mathlib.Tactic.Ring.Common.atom_pf a rfl (Eq.mpr (id (congrArg (fun _a => a ^ Nat.rawCast 1 * Nat.rawCast 1 = a ^ Nat.rawCast 1 * _a)
    (Eq.symm rfl))) (Eq.refl (a ^ Nat.rawCast 1 * Nat.rawCast 1)))) (Mathlib.Tactic.Ring.Common.sub_pf (Mathlib.Tactic.Ring.Common.neg_add (Mathlib.Tactic.Ring.Common.neg_mul a (Nat.rawCast 1) (Mathlib.Meta.NormNum.IsInt.to_raw_eq
    (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg) (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw (NSA.Obj.El (fixed ℤ)) 1)) (Eq.refl (Int.negOfNat 1))))) Mathlib.Tactic.Ring.Common.neg_zero)
    (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero a (Nat.rawCast 1) (Mathlib.Meta.NormNum.IsInt.to_isNat (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd)
    (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw (NSA.Obj.El (fixed ℤ)) 1)) (Mathlib.Meta.NormNum.IsInt.of_raw (NSA.Obj.El (fixed ℤ)) (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0)))))
    (Mathlib.Tactic.Ring.Common.add_pf_add_zero (n ^ Nat.rawCast 1 * Nat.rawCast 1 + 0))))) (Mathlib.Tactic.Ring.Common.sub_congr (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat (NSA.Obj.El (fixed ℤ)) Nat.cast_zero))
    (Mathlib.Tactic.Ring.Common.atom_pf n rfl (Eq.mpr (id (congrArg (fun _a => n ^ Nat.rawCast 1 * Nat.rawCast 1 = n ^ Nat.rawCast 1 * _a) (Eq.symm rfl))) (Eq.refl (n ^ Nat.rawCast 1 * Nat.rawCast 1))))
                            (Mathlib.Tactic.Ring.Common.sub_pf (Mathlib.Tactic.Ring.Common.neg_add (Mathlib.Tactic.Ring.Common.neg_mul n (Nat.rawCast 1) (Mathlib.Meta.NormNum.IsInt.to_raw_eq (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg)
                               (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw (NSA.Obj.El (fixed ℤ)) 1)) (Eq.refl (Int.negOfNat 1))))) Mathlib.Tactic.Ring.Common.neg_zero) (Mathlib.Tactic.Ring.Common.add_pf_zero_add
                              (n ^ Nat.rawCast 1 * Int.rawCast
                              (Int.negOfNat 1) + 0)))) (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero n (Nat.rawCast 1) (Mathlib.Meta.NormNum.IsInt.to_isNat (Mathlib.Meta.NormNum.isInt_add (Eq.refl HAdd.hAdd) (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.IsNat.of_raw (NSA.Obj.El (fixed ℤ)) 1)) (Mathlib.Meta.NormNum.IsInt.of_raw (NSA.Obj.El (fixed ℤ)) (Int.negOfNat 1)) (Eq.refl (Int.ofNat 0))))) (Mathlib.Tactic.Ring.Common.add_pf_zero_add 0))) (Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat (NSA.Obj.El (fixed ℤ)) Nat.cast_zero)))) (Mathlib.Tactic.Linarith.add_lt_of_neg_of_le (Mathlib.Tactic.Linarith.sub_neg_of_lt ‹a + n < a›) (Mathlib.Tactic.Linarith.sub_nonpos_of_le mn.nn))))) (plot_proof fun i => ma)) (plot_proof fun i => mb)) (plot_proof fun i I_2 => plot_fun fun J r x_2 a_2 => Plot.app (Plateau.legal_image p J) (Plot.app (Plot.app (lx J) (legal_auto (x_1 i) J)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) ‹Plot x_2›) (legal_auto a J)))))
  refine ⟨p.window,Y,p.space_pos,ly,fun i => Flag.StepCuts.zOn _,
    fun i t => p.image_live ((d i).clean (hceil t-a)), ?_⟩
  let z (q : I × ℝˢ) := x q.1 (hceil q.2 - a)
  have seen q : lit X q = v.pass (z q) := by
    unfold z; rw [(d q.1).cut]
    simpa [lit] using ((b q.1).integral q.2).symm
  have tz q : tokens (z q) := tx _ _
  intro T l r
  constructor
  · intro q; unfold litLen; rw [seen]
    exact p.len_rule l r (tz q)
  · intro q u b b' c
    unfold litBad
    rw [seen,seen,seen,seen,seen]
    exact p.bad_rule l r s (tz _) (tz _) (tz _) (tz _) (tz _)

end OAI.NumberTheory.RankCircuits.XTR.Vertical

namespace OAI.NumberTheory.RankCircuits.XTR

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open Vertical

theorem Equipped.carries {P : Recipient E} (h : Equipped O P) : Carries O P := by
  intro W hw live I inst b r nr mr X leg box
  obtain ⟨V,v,idc,good⟩ := h.focus hw
  have : shelf.Small I :=
    ⟨inst.finite, by
      have t : 0 ≤ (hcard I : ℝˢ) := by (suffices q0 : ∀ (x26 : Type), @LE.le ℝ _ 0 (Nat.cast (Nat.card x26)) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                              have q13 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _
                                              (fun i => Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q7 :);
                                              have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 i))) q4 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                              ρ.1.2 ≤ ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0 (q2 q11)) :); (Transfer.doneBase q1 _ q12 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q13 :)
                                            exact Transfer.doneClose _ _ q15); clear I inst b X leg box; intro I); positivity
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hnatCast (hcard I)
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := ScaleSeq.Cloud 685000000
       have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@ScaleSeq.Cloud_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
       let q9 := Tropic.Step.one q5
       have q10 := Tropic.Step.cmp_link q5 (Scale.v shelf) q6 q9 (@And.left _ _ shelf_cmp) q8
       have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q6) }) 2 q6 7 rfl rfl
       have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q6) }) 3 (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
       have q14 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) b
       have q23 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
       have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q9 7 rfl rfl
       have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
       have q29 := fun (q1 : ¬Scale.Mod shelf q2) => have q20 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard I)) q17 :); (Tropic.Step.cmp_z q5
         (Scale.v shelf) q2 q9 q1 q18 :) :); have q22 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
         (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q13 q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
         (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 2 q6 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q15 :); (Tropic.Lin.finish q5
         ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
         (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q12
         (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.v shelf) q2 q9 q1) (Tropic.Mag.twoMark q5 (Scale.v shelf)) :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q6 _
         (@Tropic.spot_intro q5 _ 2 q6 7 rfl rfl) q9 _ (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl) (@And.left _ _ shelf_cmp) q8 (@Tropic.Mag.rootMark q5 _)) _ q24 :);
         have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q23 q1 q10 _ q25 q27 :); (Tropic.Mag.finish _ _ q28 :)
       exact Classical.byContradiction q29)⟩
  have m : FitsZ ledgerD r := ⟨nr,mr⟩
  have e : -r+(r+r) = r := by ring
  obtain ⟨w,Y,pos,ly,by',seen,flag⟩ := v.carry idc h.fine live leg (m.add m)
    (a := -r) (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                              let q2 : (Hy ℝ) := -hintCast r
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := ScaleSeq.Q 510000000
                              have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@ScaleSeq.Q_large _))
                                (Tropic.Step.of_zero q5 q6 true q3)
                              let q9 := Tropic.Step.one q5
                              have q10 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q6 q9 (@And.right _ _ (@ScaleSeq.QS_cmp _)) q8
                              let q12 := Tropic.Step.two q5
                              let q13 := Tropic.Step.cost q5 (Scale.v ledgerD)
                              have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q15 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) (Tropic.fork q5 3 (fun h => q2)
                                                                 fun h => hintCast r))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.v H) fun h => Tropic.Step.cost q5 (Scale.v H)) (Tropic.fork q5 7 (fun h => Tropic.Step.zero q5)
                                (Tropic.fork q5 8 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v ledgerD)))) }
                              have q16 := Tropic.spot_intro q5 q15 4 (hintCast r) 11 rfl rfl
                              have q17 := Tropic.spot_intro q5 q15 7 (Tropic.Step.zero q5) 11 rfl rfl
                              have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) _ _ q16 _ _ q17 (Tropic.Op.negRow q5 (hintCast r))
                              have q19 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q18)
                              have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl)
                              have q25 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v H) (Scale.v G)) _ (Tropic.Mag.negUnit _ _ _ q24)
                              have q26 := Tropic.spot_intro q5 q15 2 (Scale.v ledgerD) 11 rfl rfl
                              have q28 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q24)
                              have q31 := fun (q29 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q29)
                              have q38 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v H) (Scale.v G))
                              have q41 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (@Tropic.spot_intro q5 q15 8 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) 1 2
                                (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 9 _ 11 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro q5 q15 8 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                              have q42 := Tropic.spot_intro q5 q15 9 (Tropic.Op.sub q5 2 (Scale.v ledgerD)) 11 rfl rfl
                              have q43 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v ledgerD))) (Tropic.Op.leSub q5 2 (Scale.v ledgerD)) (Scale.two_le (ScaleSeq.QS 510000000))
                              have q46 := fun (q40 : ¬Tropic.Promo q5 true q9 (Scale.v ledgerD)) => have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q26 q40)
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q42 q43) :);
                                (Tropic.Lin.finish q5 q15 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 11 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))))
                                   (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 1 (@Tropic.checked q5 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                              have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                              have q48 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v H) (Scale.v G))
                              have q49 := Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (coarse h) (Tropic.Step.cmp_link _ q12 _ _ q47 q10) (Tropic.Mag.rightMark _ _ _ _ q48)
                              have q54 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) 11 rfl rfl
                              have q56 := Tropic.spot_intro q5 q15 5 (Scale.v H) 11 rfl rfl
                              have q57 := Tropic.spot_intro q5 q15 6 (Tropic.Step.cost q5 (Scale.v H)) 11 rfl rfl
                              have q58 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) (Scale.v H) q9) (Iff.refl (¬Grow (Scale.v G) (Scale.v H) 1)) (fine h)
                              have q59 := Tropic.Mag.weak _ _ _ q12 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q5 (Scale.v H)) (Tropic.Step.cmp_z _ _ _ _ q58) q38
                              have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q15 _ _ _ (@Tropic.spot_intro q5 q15 6 _ 11 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ q48)) _ q59
                              have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q24) _ q60
                              have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) _ _ q56 (@Iff.mp _ _ (@Iff.refl _) (@fine G H κ C κ₂ E O P h)) q10 _ q61 (@Tropic.checked q5 q15 _ 11 rfl rfl)
                              have q64 := fun (q1 : ¬Scale.Mod H q2) => have q22 := (fun (q11 : ¬Tropic.Cmp q5 q12 q2 (hintCast r)) => have q20 := (Tropic.Lin.plus q5 q15 false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))
                                (Tropic.Lin.ofGood _ _ false q2 true _ _ q17 rfl) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q11) :); (Tropic.Lin.finish q5 q15 false q2 true (Tropic.Pack.spot
                                (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q20) 0
                                (@Tropic.checked q5 q15 _ 11 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v H) q2 q9 q1) :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z q5
                                (Scale.v H) q2 q9 q1) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) _ _ q16 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.v H) q2 q9 q1)
                                (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q37 := (fun (q27 : Tropic.Cmp q5 q12 q13 q9) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) _ _
                                (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) q27 q31 (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) _
                                (Tropic.Mag.plus _ _ _ _ q28 _ q32) (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) mr q23 q33 :);
                                have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35)
                                (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :); have q39 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) _ _ q26
                                (Tropic.Step.cost_ub _ _ q37) q31 q38 :); have q50 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q39 _ q49) :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _
                                (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) _ q50 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) mr q23 q51 :);
                                have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q5 q15 _ q12 q2 _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) _ _ q16 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5
                                (Scale.v H) q2 q9 q1) q38) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) q1 q10 _ q53 q54 :);
                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q62) :)
                              exact Classical.byContradiction q64)) (by rw [e]; exact box)
  rw [e] at by'
  exact ⟨_,_,Y,good w,pos,ly,by',seen,flag⟩

end OAI.NumberTheory.RankCircuits.XTR
