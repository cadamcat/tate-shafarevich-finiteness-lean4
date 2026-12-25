-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Numbers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain Tally

theorem gain_step {n : ℕˢ} (pos : 0 < n) (le : n ≤ N)
    (f : ℕˢ → G.R) (l : Legal f) :
    ∃ i : Bank, hval i < n ∧
      f n - f 0 ≤ G.res n * (f (hval i+1) - f (hval i)) := by
  have : G.Small (HFin n) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1
                                                   let q2 : (Hy ℝ) := hnatCast n
                                                   have q3 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 510000000 rfl
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Q 506000000
                                                   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) (Tropic.Step.one q5)) (@Iff.refl _) (Q_gap q3)
                                                   have q8 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) (Tropic.Step.one q5) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                   have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                                     (fun h => Tropic.Step.cost q5 q6) fun h => q6)) }) 0 (Tropic.Step.one q5) 9 rfl rfl
                                                   have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => q2)
                                                     (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 q6) fun h => q6)) }) 1 (Q 510000000) 9 rfl rfl
                                                   let q11 := Tropic.Step.two q5
                                                   have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q11 (Q 510000000) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                   have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q11 q6) (Scale.v G))
                                                   have q14 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q9 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rightMark _ _ _ _ q13)
                                                   have q15 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3
                                                     (fun h => Tropic.Step.cost q5 q6) fun h => q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) 9 rfl rfl
                                                   have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q10 q12 q8 _ q14 q15
                                                   have q17 := Tropic.Mag.joinOut _ _ _ _ q16 (@Tropic.Mag.forceOut q5 _ _ q6 _ _ q9 _ _ q10 q7 q8 _ q14 q15)
                                                   have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q9)) _ (@Tropic.Mag.marked q5 _ _ q6 _ (@Tropic.spot_intro q5 _ 3 _ 9 rfl rfl)
                                                     (@Tropic.Mag.rightMark q5 _ q11 q6 (@Tropic.Mag.leftMark q5 _ _ _ q13)))
                                                   have q21 := fun (q19 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q5 q6 true q19)
                                                   have q22 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => q2)
                                                     (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 q6) fun h => q6)) }) 4 q6 9 rfl rfl
                                                   have q23 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => q2)
                                                     (Tropic.fork q5 3 (fun h => Tropic.Step.cost q5 q6) fun h => q6)) }) 3 (Tropic.Step.cost q5 q6) 9 rfl rfl
                                                   have q24 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ q13)
                                                   have q25 := Tropic.Mag.weak _ _ _ q11 _ _ q22 _ _ q23 (Tropic.Step.cost_lb q5 q6) q21 q24
                                                   let q28 := Tropic.Op.sub q5 q2 (hnatCast 0)
                                                   have q29 := Tropic.X.Map.strict q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal n 0
                                                   have q31 := Tropic.Op.aliasEq q5 (hnatCast 0) (Tropic.Step.zero q5) Cash.NSARules.nat_zero
                                                   have q32 := @Cash.Proof.mzr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                     (Tropic.X.NF.setup q5)))
                                                   have q33 := Tropic.X.NF.scale q5 (Tropic.Step.zero q5) (hnatCast 0) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ))
                                                     (Tropic.X.NF.setup q5)) 0 1 0 0 rfl q31 rfl q32
                                                   have q34 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                     (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                   have q35 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 (hnatCast 0)) (Tropic.X.NF.atom q5 q2) q33 q34
                                                   have q38 := fun (q27 : ¬Tropic.Cmp q5 q11 q28 q2) => have q30 := (Tropic.X.D.small q5 false q28 false q2 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
                                                     (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q2) q27 :);
                                                     have q36 := (Tropic.Step.of_zero _ _ true (Tropic.X.D.donePos _ _ _ _ q30 q35) :); (@Iff.mp _ (¬Tropic.Good q5 true true q28) q29 pos q36 :)
                                                   have q41 := fun (q39 : Tropic.Good q5 false false q28) => @Iff.mp _ (¬Tropic.Good q5 true true q28) q29 pos (Tropic.Step.of_zero _ _ true q39)
                                                   have q42 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 506000000)) (nat_lit 1)
                                                     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q43 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q42 q34
                                                   have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 (hnatCast (QN 506000000))) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 (hnatCast (QN 506000000))) q43
                                                   have q45 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal n N
                                                   have q46 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (QN 506000000)))) q45 le
                                                   have q47 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                                     (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q48 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                                   have q49 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q47 q42 q48
                                                   have q50 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q44 q46) q49
                                                   have q51 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                                     (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q52 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                     (Tropic.X.NF.setup q5) (hnatCast (QN 506000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                   have q53 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q51 q52
                                                   have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (hnatCast (QN 506000000)) q6) (Tropic.X.NF.atom q5 (hnatCast (QN 506000000))) (Tropic.X.NF.atom q5 q6) q53
                                                   have q55 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) (@QN_cast _))
                                                   have q56 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 506000000)) (nat_lit 1)
                                                     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q51 q56 q48
                                                   have q58 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q54 q55) q57
                                                   have q59 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                                     (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q61 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                     (Tropic.X.NF.setup q5) (hnatCast (QN 506000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                   have q62 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q51 q61
                                                   have q64 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                     (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                   have q65 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q56 q64
                                                   have q66 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                                     (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q70 := fun (q26 : ¬Tropic.Cmp q5 q11 q2 q6) => have q60 := (Tropic.X.D.small q5 true q2 true q6 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
                                                     (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q6) q26 :);
                                                     have q63 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q60 q59) q58 q62 :); have q67 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q50 q63 q65)
                                                     (Tropic.X.NF.atom q5 q2) q66 :); have q68 := (Tropic.Step.sign_zero q5 q2 (Cash.NSARules.nat_nonneg n) q67 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q41 q68 :)
                                                   have q71 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q41
                                                   have q72 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 q2 9 rfl rfl) _ _ q22 (Classical.byContradiction q70) q71 q24
                                                   have q73 := Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q25 _ q72)
                                                   have q76 := fun (q1 : ¬Scale.Mod G q2) => have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q5 _ 2 q2 9 rfl rfl) q1 q8 _ q73 (@Tropic.checked q5 _ _ 9 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q74) :)
                                                   exact Classical.byContradiction q76))
  have : Nonempty (HFin n) := by (suffices q0 : ∀ {x9 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x9) → Nonempty (Fin x9) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                       have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                       ρ.1.2 < ρ.2) _ _ q5 :); have q13 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                                       (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ (Transfer.tr_nonempty
                                       (HFin n) _ q10) (fun (q11 : ShelfModel.Sample) => q0 (q8 q11)) :); (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ pos _ q6 q13 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
                                     exact Transfer.doneClose _ _ q16); clear n pos le this; intro n pos); exact Fin.pos_iff_nonempty.mp pos
  obtain ⟨i,k⟩ := Legal.exists_max (f:=fun i : HFin n => f (hval i+1) - f (hval i)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (l J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
                                                                                          (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
                                                                                          (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
                                                                                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                                          (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (legal_auto 1 J))))) (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2)
    (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))))
  obtain ⟨b,e⟩ : ∃ b : Bank, hval b = hval i := by
    (suffices q0 : ∀ {n : ℕ} (capture : ℕ), n ≤ capture → ∀ (i : Fin n), ∃ (b : Fin capture), b.val = i.val from (by
        set_option backward.isDefEq.respectTransparency false in
        have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q36 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 506000000) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q7 :); have q35 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run i))
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q34 := (fun (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → Fin (q2 (q9.run
          (q13.run i)))) (q15 : Rep q13.stage i q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q4 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q5 q9) q13) :);
          have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q29 := (fun (q18 : NSA.Obj.El Bank) (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q13.run (q19.run i)))))
          (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q4 (q9.run (q13.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q9) q13) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ q18 _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N q18) _ q23 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q13.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q13) q19) :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ (fun i => q14 (q19.run i)) q25 (Rep.reidx q15 q19) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q26 :); (Transfer.tr_eq _ _
          (hval q18) (hval i) _ _ q24 q27 :) :); have q30 := (Transfer.tr_ex Bank _ (fun b => hval b = hval i) (fun i b => b.val = (q14 i).val) q17 q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ (q10 (q13.run q31)) (q14 q31) :);
          (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q30 q32) :) :); (Transfer.discharge _ _ (HFin n) _ _ q12 q34 :) :); (Transfer.dischargeProof _ _ _ le _ q8 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
        exact Transfer.doneClose _ _ q40); rename_i qc0; clear n pos le qc0 this i k; intro n capture le i)
    exact ⟨⟨i,by omega⟩,rfl⟩
  refine ⟨b,by rw [e]; (suffices q0 : ∀ {n : ℕ} (i : Fin n), i.val < n from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q18 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                             (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                             have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q10 :); have q12 := (Transfer.Prog.models_push _
                             (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) q12
                             (Rep.reidx q3 q6) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => @q0 (q2 (q6.run q15)) (q7 q15) :); (Transfer.doneBase q6.stage _
                             (Transfer.finish _ _ q14 q16) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                           exact Transfer.doneClose _ _ q21); rename_i qc0; clear n pos le qc0 this i k e; intro n i); omega,?_⟩
  rw [e, ← Legal.sum_step l]
  refine le_trans (b:=Scale.sum (fun _ : HFin n => f (hval i+1) - f (hval i))) ?_ ?_
  · (suffices q0 : ∀ (i_1 : NSA.Obj.El (HFin n)), f (hval i_1 + 1) - f (hval i_1) ≤ f (hval i + 1) - f (hval i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q10 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q18 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q6 := (fun (q4 : NSA.Obj.El q1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q2 q4)) 1 :); have q7 := (@legal_auto _ _ _
          (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @hval._proof_1 n (q2 q8) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty n) q1 :); have q12 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q11 q3 :); have q13 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q7
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q14 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 1 q1 :); have q15 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q6 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q13 q14) :);
          have q16 := (Plot.app (@Scale.legal_sub G q1) (Plot.app (l q1) q15) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ (l q1) (fun i => hval (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); (Plot.app q16 q17 :)
        have q19 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f
          (hval i + 1) - f (hval i)) q18
        have q20 := @Scale.small_hFinite _ _ qi1
        have q21 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
        have q22 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q21
        have q23 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
        have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => f (hval i + 1) - f (hval i)) q19
        have q29 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El (HFin n)) (q27 : Plot q26) => @legal_auto _ _ _ (Scale.instAllLegalR G) (f (hval i + 1) - f (hval i)) q25
        have q30 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => f
          (hval i + 1) - f (hval i)) q29
        have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i_1 => f (hval i + 1) - f (hval i)) q30
        have q32 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
        have q33 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q22 q23 _ q32
        have q34 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q24 q31 True.intro q0)); exact k
  · rw [Scale.sum_const,hcard_hFin]

/-- Telescope through accuracy for walks of length
moderate-factor-times J, if differences tiny even times J. -/
theorem tiny_span {n : ℕˢ} (le : n ≤ N) (m : (n : ℝˢ) ≼ₐ[accuracy.v] J)
    (f : ℕˢ → G.R) (l : Legal f)
    (step : ∀ i : Bank, hval i < n →
      G.res J * (f (hval i+1) - f (hval i)) ≺ₐ[aim G] 1) :
    f n =ₐ[aim G] f 0 := by
  rcases (show 0 ≤ n by (suffices q0 : ∀ {x9 : ℕ}, @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x9 from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q9 := (fun
                              (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :);
                              have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => @q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                            exact Transfer.doneClose _ _ q11); clear n le m step; intro n); omega).eq_or_lt with e|pos
  · rw [←e]; (set_option backward.isDefEq.respectTransparency false in
              have q2 := @Scale.instIsStrictOrderedRingR G
              let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
              have q4 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => f 0 - f 0) fun h => f 0 }) 0 (f 0 - f 0) 5 rfl rfl
              have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => f 0 - f 0) fun h => f 0 }) 1 (f 0) 5 rfl rfl
              have q6 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q5 (Tropic.Op.subRow q3 (f 0) (f 0))
              have q7 := Tropic.Lin.ofZero _ _ false (f 0 - f 0) _ (Tropic.Lin.rzNeg _ _ _ q6)
              let q9 := Tropic.Step.one q3
              have q13 := fun (q11 : Tropic.Good q3 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
              have q16 := fun (q1 : ¬AlmostEq (aim G) (f 0) (f 0)) => have q10 := (fun (q8 : ¬Tropic.Cmp q3 (Scale.res G (Scale.v accuracy)) q9 (f 0 - f 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q14 := (Tropic.Step.cmp_link _ _ _ _
                (Classical.byContradiction q10) q13 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q7 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
              exact Classical.byContradiction q16)
  obtain ⟨i,a,u⟩ := gain_step (l := by exact fun I => l I) pos le f
  obtain ⟨k,b,v⟩ := gain_step (l := by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (l J) ‹Plot x›)) pos le (-f)
  simp only [Pi.neg_apply,neg_sub_neg] at v
  have nm : G.res n ≼ₐ[aim G] G.res J := by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             let q2 : (Hy ℝ) := hnatCast n
                                             let q3 : (Hy ℝ) := hnatCast J
                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                             let q7 := Q 503000000
                                             let q8 := Tropic.Step.zero q6
                                             have q10 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q8 q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
                                             let q11 := Scale.v accuracy
                                             let q12 := Tropic.Step.one q6
                                             have q13 := Tropic.Step.cmp_link q6 q11 q7 q12 (@And.right _ _ (@QS_cmp _)) q10
                                             have q14 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 510000000 rfl
                                             let q15 := Q 505000000
                                             have q16 := @Iff.mp _ (¬Tropic.Cmp q6 q15 (Q 510000000) q12) (@Iff.refl _) (Q_gap q14)
                                             let q17 := Scale.R.val (Scale.res G q3)
                                             let q18 := q3 - q17
                                             let q19 := Tropic.Step.cost q6 q11
                                             let q20 := Scale.R.val (Scale.res G q11)
                                             let q21 := Scale.R.val (Scale.res G q2)
                                             let q22 := q11 - q20
                                             let q23 := q2 - q21
                                             have q24 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => q18)
                                                                                   fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                   Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 1 (Q 510000000) 11 rfl rfl
                                             have q25 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => q18)
                                                                                   fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                   Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 0 q12 11 rfl rfl
                                             let q26 := Tropic.Step.two q6
                                             let q27 := Tropic.Mag.join q6 q26 (Scale.v G)
                                             have q28 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q27)
                                             have q29 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q25 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q16) q28
                                             have q30 := @Iff.mp _ (¬Tropic.Cmp q6 q26 (Q 510000000) q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                             have q31 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => q18)
                                                                                fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h => q17))
                                               (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                             have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q24 q30 q13 _ q29 q31
                                             have q34 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q26 q15) (Scale.v G))
                                             have q35 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q25 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.rightMark _ _ _ _ q34)
                                             have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q24 q30 q13 _ q35 q31
                                             have q37 := Tropic.Mag.joinOut _ _ _ _ q36 (@Tropic.Mag.forceOut q6 _ _ q15 q12 _ q25 _ _ q24 q16 q13 _ q35 q31)
                                             have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q25)) _ (@Tropic.Mag.marked q6 _ _ q15 _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl)
                                               (@Tropic.Mag.rightMark q6 _ q26 q15 (@Tropic.Mag.leftMark q6 _ _ _ q34)))
                                             have q39 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                                             have q40 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q15 q12) (@Iff.refl _) (Q_gap q39)
                                             have q41 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => q18)
                                                                                   fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                   Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 3 q15 11 rfl rfl
                                             have q42 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => q18)
                                                                                   fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                   Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 5 (Tropic.Step.cost q6 q15) 11 rfl rfl
                                             have q43 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ _ q34)
                                             have q44 := Tropic.Mag.weak _ _ _ q26 _ _ q41 _ _ q42 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q40) q43
                                             let q46 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                             have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q48 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1)
                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                             have q49 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q47 q48
                                             have q50 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q15) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q15) q49
                                             have q51 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q15) (@QN_cast _))
                                             have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                               (⟨0, 1, 0⟩) rfl
                                             have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                             have q54 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q47 q52 q53
                                             have q55 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q50 q51) q54
                                             have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q58 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1)
                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                             have q59 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q47 q58
                                             have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                               (⟨1, 0, 0⟩) rfl
                                             have q69 := fun (q33 : ¬Tropic.Cmp q6 (Scale.v G) q3 q12) => have q64 := (fun (q45 : ¬Tropic.Cmp q6 q26 q3 q15) => have q57 := (Tropic.X.D.small q6 true q3 true q15 (@Cash.Proof.leaf (Hy ℝ)
                                               (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q46) (Tropic.X.NF.atom q6 q15) q45 :); have q60 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q57 q56) q55 q59 :);
                                               have q62 := (Tropic.X.D.doneNeg _ _ _ _ _ q60 (Tropic.X.NF.atom q6 q3) q61 :); have q63 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (QN 505000000)) q62 :);
                                               (Tropic.Step.cmp_z _ _ _ _ q33 q63 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) _ _ q41 (Classical.byContradiction q64)
                                               (Tropic.Step.cmp_z _ _ _ _ q33) q43 :); have q66 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q44 _ q65) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _
                                               (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) q33 q13 _ q66 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q67) :)
                                             have q70 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q69)
                                             have q71 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q12 q18) (@Iff.refl _) q70
                                             have q76 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q26 q7) q15) (Scale.v G))
                                             have q77 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q25 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.rightMark _ _ _ _ q76)
                                             have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q24 q30 q13 _ q77 q31
                                             have q79 := Tropic.Mag.weak _ _ _ q26 _ _ q41 _ _ q42 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q40) (@Tropic.Mag.leftMark q6 _ q26 q7 (@Tropic.Mag.leftMark q6 _ _ q15
                                               (@Tropic.Mag.leftMark q6 _ _ _ q76)))
                                             have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q15 _ q42 (@Tropic.Mag.rightMark q6 _ _ q15 (@Tropic.Mag.leftMark q6 _ _ _ q76))) _ q79
                                             have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q25)) _ q80
                                             have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q41 q40 q13 _ q81 (@Tropic.checked q6 _ _ 11 rfl rfl)
                                             have q83 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q82) (@Tropic.Mag.forceOut q6 _ _ q15 q12 _ q25 _ _ q24 q16 q13 _ q77 q31)
                                             have q87 := fun (q85 : Tropic.Good q6 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q85)
                                             have q92 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => q18)
                                                                                   fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                   Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 10 q7 11 rfl rfl
                                             have q93 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q7 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                             have q94 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => q18)
                                                                                fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h => q17))
                                               (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) 11 rfl rfl
                                             have q96 := fun (q84 : Tropic.Cmp q6 q26 q19 q12) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 6 q19 11 rfl rfl) _ _ q25 q84 q87 (Tropic.Mag.rootMark q6 q26) :);
                                               have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q26 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q25))) _ q88 :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _
                                               (@Tropic.spot_intro q6 _ 6 q19 11 rfl rfl) _ q89 (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 10 q7 11 rfl rfl) _ _ q25
                                               (@And.right _ _ (@QS_cmp _)) q10 q90 :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q92 q93 q13 _ q91 q94 :); (Tropic.Mag.finish _ _ q95 :)
                                             have q97 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => q18)
                                                                                   fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                   Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 6 q19 11 rfl rfl
                                             have q98 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h => q18)
                                                                                   fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                   Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 9 q11 11 rfl rfl
                                             have q99 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ q15 (@Tropic.Mag.leftMark q6 _ _ _ q76))
                                             have q100 := Tropic.Mag.weak _ _ _ q26 _ _ q97 _ _ q98 (Tropic.Step.cost_ub _ _ q96) q87 q99
                                             have q101 := Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.cost_ub _ _ q96) q87
                                             have q102 := Tropic.Mag.weak _ _ _ _ _ _ q98 _ _ q25 (@And.left _ _ (@QS_cmp _)) q101 (@Tropic.Mag.rightMark q6 _ q26 q7 (@Tropic.Mag.leftMark q6 _ _ q15 (@Tropic.Mag.leftMark q6 _ _ _ q76)))
                                             have q103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q25))) _ (Tropic.Mag.plus _ _ _ _ q100 _ q102)
                                             have q104 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 6 q19 11 rfl rfl) _ q103 (@Tropic.checked q6 _ _ 11 rfl rfl)
                                             have q105 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h =>
                                                                                    q18) fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                    Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 13 q2 11 rfl rfl
                                             have q106 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h =>
                                                                                    q18) fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                    Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 4 q3 11 rfl rfl
                                             have q118 := fun (q74 : ¬Tropic.Cmp q6 (Scale.v G) q2 q12) => have q107 := (Tropic.Mag.weak _ _ _ _ _ _ q105 _ _ q106 m (Tropic.Step.cmp_z _ _ _ _ q74) q104 :);
                                               have q108 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q25)) _ q107 :); have q112 := (fun (q75 : Tropic.Cmp q6 q26 q3 q15) =>
                                               have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q15 _ q42 (@Tropic.Mag.rightMark q6 _ _ q15 (@Tropic.Mag.leftMark q6 _ _ _ q76))) _ (@Tropic.Mag.plus q6 _ _ _ q79 _
                                               (@Tropic.Mag.weak q6 _ _ q26 q3 _ q106 q15 _ q41 q75 (@Tropic.Step.cmp_link q6 q11 q2 q3 m (Tropic.Step.cmp_z _ _ _ _ q74)) q99)) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _
                                               (@Tropic.spot_intro q6 _ 13 q2 11 rfl rfl) q74 q13 _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                               (Tropic.Mag.joinOut _ _ _ _ q83 q110) :) :); have q113 := (Tropic.X.D.small q6 true q3 true q15 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q46)
                                               (Tropic.X.NF.atom q6 q15) q112 :); have q114 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q113 q56) q55 q59 :); have q115 := (Tropic.X.D.doneNeg _ _ _ _ _ q114
                                               (Tropic.X.NF.atom q6 q3) q61 :); have q116 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (QN 505000000)) q115 :); (Tropic.Step.cmp_link q6 q11 q2 q3 m (Tropic.Step.cmp_z _ _ _ _ q74) q116 :)
                                             have q119 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q118)
                                             have q120 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q12 q23) (@Iff.refl _) q119
                                             have q128 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q25)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ q11 _ q97 q104) _
                                               (@Tropic.Mag.weak q6 _ _ q26 q11 _ q98 q19 _ q97 (@Tropic.Step.cost_lb q6 q11) q101 q99))
                                             have q131 := fun (q127 : ¬Tropic.Cmp q6 (Scale.v G) q11 q12) => have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q98 q127 q13 _ q128 (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q129) :)
                                             have q132 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q131)
                                             have q133 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q12 q22) (@Iff.refl _) q132
                                             have q134 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q27 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q25))) _ (@Tropic.Mag.scaleLB q6 _ q27 q11 _ q97)
                                             have q138 := fun (q126 : Tropic.Cmp q6 q26 q11 q22) => have q135 := (Tropic.Mag.plus _ _ _ _ q134 _ (@Tropic.Mag.plus q6 _ q27 _ (@Tropic.Mag.weak q6 _ q27 q26 q19 _ q97 q11 _ q98
                                               (Tropic.Step.cost_ub _ _ q96) q87 (@Tropic.Mag.leftMark q6 q27 q26 _ (Tropic.Mag.rootMark q6 q27))) _ (@Tropic.Mag.weak q6 _ q27 q26 q11 _ q98 q22 _
                                               (@Tropic.spot_intro q6 _ 14 q22 11 rfl rfl) q126 q101 (@Tropic.Mag.leftMark q6 q27 q26 _ (Tropic.Mag.rootMark q6 q27)))) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                               (@Tropic.spot_intro q6 _ 14 q22 11 rfl rfl) _ _ q25 q133 (Tropic.Step.cmp_link _ _ _ _ q126 q101) _ q135 (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q136) :)
                                             have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                               (⟨1, 0, 0⟩) rfl
                                             have q140 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1)
                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                             have q141 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q139 q140
                                             have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 q20) (Tropic.X.NF.atom q6 q11) (Tropic.X.NF.atom q6 q20) q141
                                             have q143 := Tropic.X.D.small q6 false q11 false q22 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                               (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                               (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q142 q138
                                             have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                               (⟨0, 1, 0⟩) rfl
                                             have q146 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q145 q140
                                             have q149 := fun (q125 : ¬Tropic.Cmp q6 q26 q11 q20) => have q144 := (Tropic.X.D.small q6 false q11 false q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                               (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q20) q125 :); have q147 := (Tropic.X.D.donePos _ _ _ _
                                               (Tropic.X.D.plus _ _ _ _ _ _ q144 q143 q146) (Tropic.X.NF.atom q6 q11) :); (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.cost_ub _ _ q96) q87 q147 :)
                                             have q150 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q101
                                             have q151 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h =>
                                                                                    q18) fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                    Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 8 q20 11 rfl rfl
                                             have q152 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q6 2 (fun h =>
                                                                                    q18) fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q19) fun h =>
                                                                                    Tropic.Step.cost q6 q20))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q11) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                               q17)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q21) fun h => q2) (Tropic.fork q6 14 (fun h => q22) fun h => q23))) }) 7 (Tropic.Step.cost q6 q20) 11 rfl rfl
                                             have q153 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q26 q20)
                                             have q154 := Tropic.Mag.weak _ _ _ q26 _ _ q151 _ _ q152 (Tropic.Step.cost_lb q6 q20) q150 (Tropic.Mag.leftMark _ _ _ _ q153)
                                             have q155 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q20 _ (@Tropic.spot_intro q6 _ 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ q26 q20 (@Tropic.Mag.rootMark q6 _))) _ q154
                                             have q156 := Tropic.Mag.plus _ _ _ _ q155 _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q26 q19 _ q97 q11 _ q98 (Tropic.Step.cost_ub _ _ q96) q87 (Tropic.Mag.leftMark _ _ _ _ q153)) _
                                               (@Tropic.Mag.weak q6 _ _ q26 q11 _ q98 q20 _ q151 (Classical.byContradiction q149) q101 (Tropic.Mag.leftMark _ _ _ _ q153)))
                                             have q157 := Tropic.Mag.forceMark _ _ _ _ _ q97 _ q156 (@Tropic.checked q6 _ _ 11 rfl rfl)
                                             have q158 := Tropic.Mag.weak _ _ _ _ _ _ q92 _ _ q25 (@And.right _ _ (@QS_cmp _)) q10 q157
                                             have q159 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q92 q93 q13 _ q158 q94
                                             have q163 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q15) (@QN_cast _))
                                             have q165 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q46)
                                             have q166 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q61 q165
                                             have q170 := fun (q162 : ¬Tropic.Cmp q6 q26 q15 q3) => have q164 := (Tropic.X.D.small q6 true q15 true q3 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                               (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q3) q162 :); have q167 := (Tropic.X.D.plus _ _ _ _ _ _
                                               (Tropic.X.D.negate _ _ _ _ _ q164 q52) (Tropic.X.D.good _ _ q15 _ _ _ q50 q163) q166 :); have q168 := (Tropic.X.D.doneNeg _ _ _ _ _ q167 (Tropic.X.NF.atom q6 q15) q47 :);
                                               (@Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q8 q15) (@And.left _ _ (@Q_large _)) q168 :)
                                             have q174 := fun (q161 : ¬Tropic.Cmp q6 q26 q3 q15) => have q171 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q6 _ q3 _ _ _ (@Tropic.X.D.negate q6 _ q3 _ _
                                               (@Tropic.X.D.small q6 _ q3 _ q15 _ (Tropic.X.NF.atom q6 q15) q161) q56) q55 q59) (Tropic.X.NF.atom q6 q3) q61 :); have q172 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast
                                               (QN 505000000)) q171 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q170) (Tropic.Step.cmp_z _ _ _ _ q40) q172 :)
                                             have q175 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q170) (Tropic.Step.cmp_z _ _ _ _ q40)
                                             have q176 := Tropic.Mag.weak _ _ _ _ _ _ q106 _ _ q41 (Classical.byContradiction q174) q175 (Tropic.Mag.leftMark _ _ _ _ q153)
                                             have q183 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                               (⟨1, 0, 0⟩) rfl
                                             have q184 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1)
                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                             have q185 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q183 q184
                                             have q186 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q21) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q21) q185
                                             have q188 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                               (⟨0, 1, 0⟩) rfl
                                             have q189 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q188 q183 q53
                                             have q190 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1)
                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                             have q191 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q188 q190
                                             have q201 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                               (⟨0, 1, 0⟩) rfl
                                             have q202 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                               (⟨1, 0, 0⟩) rfl
                                             have q203 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1)
                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                             have q204 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q202 q203
                                             have q205 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q17) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q17) q204
                                             have q207 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q52 q202 q53
                                             have q208 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1)
                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                             have q209 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q61 q208
                                             have q210 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q46) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
                                               (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                             have q211 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q209 q210
                                             have q213 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q202 q165
                                             have q222 := fun (q1 : ¬Grow (aim G) (Scale.res G q2) (Scale.res G q3)) => have q123 := (fun (q122 : Tropic.Cmp q6 q20 q21 q17) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q122) :);
                                               have q199 := (fun (q73 : Tropic.Promo q6 true q15 q17) => have q160 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q73) (Tropic.Step.cmp_z _ _ _ _ q40) :); have q181 := (fun
                                               (q124 : Tropic.Cmp q6 q26 q21 q2) => have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ q11 q2 _ q105 q3 _ q106 m (@Tropic.Step.cmp_link q6 q26 q21 q2 q124
                                               (@Tropic.Step.cmp_z q6 q20 q21 q17 q123)) q157) _ q176 :); have q178 := (Tropic.Mag.plus _ _ _ _ q177 _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q26 q15 _ q41 q17 _
                                               (@Tropic.spot_intro q6 _ 11 q17 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q73) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.leftMark _ _ _ _ q153)) _ (@Tropic.Mag.weak q6 _ _ q26 q21 _
                                               (@Tropic.spot_intro q6 _ 12 q21 11 rfl rfl) q2 _ q105 q124 (@Tropic.Step.cmp_z q6 q20 q21 q17 q123) (Tropic.Mag.leftMark _ _ _ _ q153))) :); have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                               (@Tropic.spot_intro q6 _ 11 q17 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 12 q21 11 rfl rfl) q123 q160 _ q178 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                               (Tropic.Mag.joinOut _ _ _ _ q159 q179) :) :); have q182 := (Tropic.X.D.small q6 false q21 false q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                               (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q2) q181 :); have q194 := (fun (q121 : ¬Tropic.Cmp q6 q26 q21 q23) =>
                                               have q187 := (Tropic.X.D.small q6 false q21 true q23 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                               (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                               (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q186 q121 :); have q192 := (Tropic.X.D.plus _ _ _ _ _ _ q182
                                               (Tropic.X.D.negate _ _ _ _ _ q187 q189) q191 :); have q193 := (Tropic.X.D.donePos _ _ _ _ q192 (Tropic.X.NF.atom q6 q21) :); (Tropic.Step.cmp_z _ _ _ _ q123 q193 :) :);
                                               have q195 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q194) (Tropic.Step.cmp_z _ _ _ _ q123) :); have q196 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q27 _
                                               (@Tropic.Mag.strong q6 _ q27 q20 q17 _ (@Tropic.spot_intro q6 _ 11 q17 11 rfl rfl) q21 _ (@Tropic.spot_intro q6 _ 12 q21 11 rfl rfl) q123 q160) _
                                               (@Tropic.Mag.strong q6 _ q27 q7 q12 _ q25 q15 _ q41 q40 q13)) _ (@Tropic.Mag.plus q6 _ q27 _ (@Tropic.Mag.weak q6 _ q27 q26 q15 _ q41 q17 _ (@Tropic.spot_intro q6 _ 11 q17 11 rfl rfl)
                                               (Tropic.Step.promo_cmp _ _ _ _ q73) (Tropic.Step.cmp_z _ _ _ _ q40) (@Tropic.Mag.leftMark q6 q27 q26 _ (Tropic.Mag.rootMark q6 q27))) _ (@Tropic.Mag.weak q6 _ q27 q26 q21 _
                                               (@Tropic.spot_intro q6 _ 12 q21 11 rfl rfl) q23 _ (@Tropic.spot_intro q6 _ 15 q23 11 rfl rfl) (Classical.byContradiction q194) (Tropic.Step.cmp_z _ _ _ _ q123)
                                               (@Tropic.Mag.leftMark q6 q27 q26 _ (Tropic.Mag.rootMark q6 q27)))) :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 15 q23 11 rfl rfl) _ _ q25 q120 q195 _ q196
                                               (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q197) :) :); have q200 := (Tropic.X.D.lack q6 q15 true q17 (@Cash.Proof.leaf (Hy ℝ)
                                               (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q17) q199 :);
                                               have q217 := (fun (q72 : ¬Tropic.Promo q6 true q15 q18) => have q206 := (Tropic.X.D.lack q6 q15 true q18 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ)
                                               (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ)
                                               (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q205 q72 :);
                                               have q212 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q206 q207) (Tropic.X.D.good _ _ q15 _ _ _ q50 q163) q211 :); have q214 := (Tropic.X.D.plus _ _ _ _ _ _
                                               (Tropic.X.D.negate _ _ _ _ _ q200 q201) q212 q213 :); have q215 := (Tropic.X.D.doneNeg _ _ _ _ _ q214 (Tropic.X.NF.atom q6 q15) q47 :); (@Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15)
                                               (Tropic.Op.ltNot q6 q8 q15) (@And.left _ _ (@Q_large _)) q215 :) :); have q218 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q217) :);
                                               have q219 := (Tropic.Step.cmp_link _ q26 _ _ q218 (Tropic.Step.cmp_z _ _ _ _ q40) :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 q18 11 rfl rfl) _ _ q25 q71 q219 _
                                               (@Tropic.Mag.plus q6 _ q27 _ (@Tropic.Mag.strong q6 _ q27 q7 q12 _ q25 q15 _ q41 q40 q13) _ (@Tropic.Mag.weak q6 _ q27 q26 q15 _ q41 q18 _ (@Tropic.spot_intro q6 _ 2 q18 11 rfl rfl) q218
                                               (Tropic.Step.cmp_z _ _ _ _ q40) (@Tropic.Mag.leftMark q6 q27 q26 _ (Tropic.Mag.rootMark q6 q27)))) (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q220) :)
                                             exact Classical.byContradiction q222)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR G
   let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
   let q4 := Scale.res G (Scale.v accuracy)
   let q5 := Tropic.Step.one q3
   let q6 := Scale.res G (hnatCast J)
   let q7 := f (hval k + 1)
   let q8 := q7 - f (hval k)
   let q9 := q6 * q8
   have q10 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q9) (@Iff.refl _) (step _ b)
   let q12 := Scale.res G (hnatCast n)
   let q14 := f n - f 0
   let q15 := f (hval i + 1)
   let q16 := q15 - f (hval i)
   let q17 := q12 * q16
   let q18 := Tropic.Op.sub q3 q14 q17
   let q19 := f (hval k) - q7
   let q20 := q12 * q19
   let q22 := Tropic.Step.two q3
   have q25 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q15 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3)))
   have q26 := @Cash.Proof.preL _ (Tropic.X.NF.setup q3) q12 _ _ _ 1 q25
   have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
   have q28 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f (hval i)) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3)))
   have q29 := @Cash.Proof.preL _ (Tropic.X.NF.setup q3) q12 _ _ _ 1 q28
   have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
   have q31 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.pre (Scale.R G)
     (Tropic.X.NF.setup q3) q15 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))))) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1)
     (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f (hval i)) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3)))))
   have q32 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ q27 q30 q31
   let q33 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3)))
   let q34 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.pre (Scale.R G)
     (Tropic.X.NF.setup q3) (f (hval i)) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))))) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12
     (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q15 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3)))))
   have q35 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f (hval i)) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q36 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q15 (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3))))
   have q37 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q35 q36
   have q38 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q15 (f (hval i))) (Tropic.X.NF.atom q3 q15) (Tropic.X.NF.atom q3 (f (hval i))) q37
   have q39 := Tropic.X.NF.mul q3 q12 q16 q17 q33 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q15 (nat_lit 1)
     (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f (hval i)) (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3))))) q34 (@Eq.refl (Scale.R G) q17) (Tropic.X.NF.atom q3 q12) q38 q32
   let q41 := q6 * q16
   have q42 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q41) (@Iff.refl _) (step _ a)
   have q51 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19)
                                         fun h => q20))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h =>
     q17))) }) 1 q5 19 rfl rfl
   have q52 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19)
                                         fun h => q20))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h =>
     q17))) }) 2 q14 19 rfl rfl
   have q54 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19)
                                         fun h => q20))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h =>
     q17))) }) 3 q12 19 rfl rfl
   have q55 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19)
                                         fun h => q20))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h =>
     q17))) }) 10 q16 19 rfl rfl
   have q56 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19)
                                         fun h => q20))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h =>
     q17))) }) 11 q17 19 rfl rfl
   have q62 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19)
                                         fun h => q20))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h =>
     q17))) }) 9 q41 19 rfl rfl
   have q63 := Tropic.checked q3 ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19)
                                      fun h => q20))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h => q17))) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))))) 19 rfl rfl
   have q67 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f 0) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q68 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f n) (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3))))
   have q69 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q67 q68
   have q70 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (f n) (f 0)) (Tropic.X.NF.atom q3 (f n)) (Tropic.X.NF.atom q3 (f 0)) q69
   have q71 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f (hval i)) (nat_lit 1) (@Cash.Proof.eps
     (Scale.R G) (Tropic.X.NF.setup q3)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q71 q68
   have q73 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q15 (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f 0) (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3))))
   have q75 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q73 q74
   have q76 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f n) (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f 0) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))))
   have q77 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q72 q75 q76
   have q78 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q14 q17) q70 q39 q77
   have q79 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f (hval i)) (nat_lit 1) (@Cash.Proof.eps
     (Scale.R G) (Tropic.X.NF.setup q3)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q79 q68
   have q81 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q15 (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q81 q74
   have q83 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q80 q82 q76
   have q92 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q3))
   have q93 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q79 q81 q92
   let q95 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f (hval k)) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))
   have q96 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q3) q95
   have q97 := @Cash.Proof.preL _ (Tropic.X.NF.setup q3) q12 _ _ _ 1 q96
   have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
   let q99 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q7 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))
   have q100 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q3) q99
   have q101 := @Cash.Proof.preL _ (Tropic.X.NF.setup q3) q12 _ _ _ 1 q100
   have q102 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q101 (@Eq.refl Bool true)
   have q103 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) q95)) (@Cash.Proof.leaf (Scale.R G)
     (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) q99))
   have q104 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ q98 q102 q103
   let q105 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) q99)) (@Cash.Proof.leaf (Scale.R G)
     (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) q95))
   have q106 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q95)
   have q108 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q106 q107
   have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (f (hval k)) q7) (Tropic.X.NF.atom q3 (f (hval k))) (Tropic.X.NF.atom q3 q7) q108
   have q110 := Tropic.X.NF.mul q3 q12 q19 q20 q33 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q95) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3)
     (⟨0, 1, 0⟩) q99)) q105 (@Eq.refl (Scale.R G) q20) (Tropic.X.NF.atom q3 q12) q109 q104
   have q111 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) q99) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q112 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) q95) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q111 q112 q92
   have q115 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f n) (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3))))
   have q116 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) q99) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q117 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) q95) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q117 q115
   have q119 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q116 q118 q115
   have q120 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f n) (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f 0) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))))
   have q121 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q119 q120
   have q122 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f n) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f 0) (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3))))
   have q124 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q122 q123
   have q125 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (f 0) (f n)) (Tropic.X.NF.atom q3 (f 0)) (Tropic.X.NF.atom q3 (f n)) q124
   have q126 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (f 0 - f n) q20) q125 q110 q121
   have q127 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (f 0 - f n) q20)) (Tropic.Op.leSub q3 (f 0 - f n) q20) v
   have q128 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f 0) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q117 q122 q92
   have q130 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q116 q129 q92
   have q131 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q130 q128 q92
   have q132 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q126 q127) q131
   have q133 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f n) (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q3))))
   have q134 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q117 q133
   have q135 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q116 q134 q133
   have q136 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q135 q76
   have q137 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.pre (Scale.R G)
     (Tropic.X.NF.setup q3) (f (hval i)) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))))) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f n)
     (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))))
   have q138 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.pre (Scale.R G)
     (Tropic.X.NF.setup q3) q15 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))))) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f 0) (nat_lit 1)
     (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))))
   have q139 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3)
     (f n) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.pre (Scale.R G)
     (Tropic.X.NF.setup q3) (f (hval i)) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3)))))) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q12 (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) q15 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3))))) (@Cash.Proof.leaf (Scale.R G)
     (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q3) (f 0) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q3)))))
   have q140 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q137 q138 q139
   have q149 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q150 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q99)
   have q151 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q149 q150
   have q152 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q7 (f (hval k))) (Tropic.X.NF.atom q3 q7) (Tropic.X.NF.atom q3 (f (hval k))) q151
   have q154 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q3) q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q149 q154 q92
   have q164 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19)
                                          fun h => q20))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h =>
     q17))) }) 6 q6 19 rfl rfl
   have q165 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19)
                                          fun h => q20))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h =>
     q17))) }) 7 q8 19 rfl rfl
   have q166 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19)
                                          fun h => q20))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h =>
     q17))) }) 0 q9 19 rfl rfl
   have q173 := fun (q1 : ¬AlmostEq (aim G) (f n) (f 0)) => have q24 := (fun (q23 : ¬Tropic.Cmp q3 q4 q5 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24)
     (Tropic.Step.cmp_z _ _ _ _ q10) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ q52 (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rootMark q3 q4) :); have q65 := (fun
     (q40 : Tropic.Cmp q3 q22 q14 q17) => have q46 := (fun (q43 : Tropic.Good q3 false false q12) => Tropic.Step.cmp_link _ _ _ _ q40 q44 (Tropic.Step.prod_left q3 q12 q16 q17 rfl q43) :); have q49 := (fun
     (q47 : Tropic.Good q3 false false q16) => Tropic.Step.cmp_link _ _ _ _ q40 q44 (Tropic.Step.prod_right q3 q12 q16 q17 rfl q47) :); have q50 := (Tropic.Step.prod_nz q3 q6 q16 q41 rfl (Tropic.Step.cmp_link q3 q4 q12 q6 nm q46) q49 :);
     have q57 := (Tropic.Mag.ofMul _ _ _ _ q54 _ _ q55 _ _ q56 (@Eq.refl (Scale.R G) q17) (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q58 := (Tropic.Mag.ofUnit q3
     ({ base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q9) (Tropic.fork q3 1 (fun h => q5) fun h => q14)) (Tropic.fork q3 3 (fun h => q12) (Tropic.fork q3 4 (fun h => q19) fun h => q20))) (Tropic.fork q3 8
     (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q8) fun h => q18)) (Tropic.fork q3 9 (fun h => q41) (Tropic.fork q3 10 (fun h => q16) fun h => q17))) }) q4 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))) q57 :); have q59 := (Tropic.Mag.ofUnit _ _ q4 _ (@Tropic.Mag.negUnit q3 _ _ (@Tropic.Mag.ofMul q3 _ q6 _
     (@Tropic.spot_intro q3 _ 6 q6 19 rfl rfl) q16 _ q55 q41 _ (@Tropic.spot_intro q3 _ 9 q41 19 rfl rfl) rfl q50)) :); have q60 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.plus q3 _ q4 _ (@Tropic.Mag.weak q3 _ q4 q4 q12 _ q54 q6 _
     (@Tropic.spot_intro q3 _ 6 q6 19 rfl rfl) nm q46 (Tropic.Mag.rootMark q3 q4)) _ (@Tropic.Mag.weak q3 _ q4 q22 q14 _ q52 q17 _ q56 q40 q44 (@Tropic.Mag.twoMark q3 q4))) :); have q61 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q53 _ q58) _ q60 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ q51 q42 q50 _ q61 q63 :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.X.D.small q3 false q14 false q17 q34 q39 q65 :);
     have q86 := (fun (q21 : ¬Tropic.Cmp q3 q22 q14 q18) => have q84 := (Tropic.X.D.plus _ _ _ _ _ _ q66 (Tropic.X.D.small _ false _ false _ _ q78 q21) q83 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24)
     (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.X.D.donePos _ _ _ _ q84 q70) :) :); have q88 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q44 :); have q91 := (fun (q87 : Tropic.Promo q3 true q18 q17) =>
     have q89 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q87) q88 :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ q56 _ _ q52 q65 q89 _ (@Tropic.Mag.plus q3 _ q22 _ (@Tropic.Mag.weak q3 _ q22 q22 q14 _ q52 q18 _
     (@Tropic.spot_intro q3 _ 8 q18 19 rfl rfl) (Classical.byContradiction q86) q44 (@Tropic.Mag.rootMark q3 q22)) _ (@Tropic.Mag.weak q3 _ q22 q22 q18 _ (@Tropic.spot_intro q3 _ 8 q18 19 rfl rfl) q17 _ q56
     (Tropic.Step.promo_cmp _ _ _ _ q87) q88 (@Tropic.Mag.rootMark q3 q22))) (@Tropic.checked q3 _ _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q90 :) :); have q94 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack q3 q18 true q17 q34 q39 q91) q93 :); have q144 := (fun (q13 : ¬Tropic.Promo q3 true q18 q20) => have q114 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q3 q18 true q20 q105 q110 q13) q113 :);
     have q141 := (Tropic.X.D.plus _ _ _ _ _ _ q94 (Tropic.X.D.plus _ _ _ _ _ _ q114 q132 q136) q140 :); have q142 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q141 q78) (@Iff.mp _ _ (@Tropic.Op.leSub q3 q14 q17) u) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q44 q142 :) :); have q145 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q144) :); have q147 := (fun (q11 : Tropic.Good q3 false false q12) =>
     Tropic.Step.cmp_link _ q22 _ _ q145 q88 (Tropic.Step.prod_left q3 q12 q19 q20 rfl q11) :); have q158 := (fun (q148 : ¬Tropic.Cmp q3 q22 q19 q8) => have q153 := (Tropic.X.D.small q3 false q19 true q8 (@Cash.Proof.node (Scale.R G)
     (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q95) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q99)) q152 q148 :); have q156 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q153 q155) q109 :); (Tropic.Step.cmp_link _ q22 _ _ q145 q88 (Tropic.Step.prod_right q3 q12 q19 q20 rfl q156) :) :); have q161 := (fun (q159 : Tropic.Good q3 false false q19) =>
     Tropic.Step.cmp_link _ q22 _ _ q145 q88 (Tropic.Step.prod_right q3 q12 q19 q20 rfl q159) :); have q162 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q161 :); have q163 := (Tropic.Step.prod_nz q3 q6 q8 q9 rfl
     (Tropic.Step.cmp_link q3 q4 q12 q6 nm q147) q162 :); have q167 := (Tropic.Mag.ofMul _ _ _ _ q164 _ _ q165 _ _ q166 (@Eq.refl (Scale.R G) q9) q163 :); have q168 := (Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q167) :);
     have q169 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q4 _ (@Tropic.Mag.ofMul q3 _ q12 _ q54 q19 _ (@Tropic.spot_intro q3 _ 4 q19 19 rfl rfl) q20 _ (@Tropic.spot_intro q3 _ 5 q20 19 (@Eq.refl (Scale.R G) q20) rfl) (@Eq.refl
     (Scale.R G) q20) (@Tropic.Step.cmp_link q3 q22 q18 q20 q145 q88))) _ q168 :); have q170 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q3 _ q4 _ (@Tropic.Mag.weak q3 _ q4 q4 q12 _ q54 q6 _ q164 nm q147 (Tropic.Mag.rootMark q3 q4)) _
     (@Tropic.Mag.weak q3 _ q4 q22 q19 _ (@Tropic.spot_intro q3 _ 4 q19 19 rfl rfl) q8 _ q165 (Classical.byContradiction q158) q161 (@Tropic.Mag.twoMark q3 q4))) _ (@Tropic.Mag.plus q3 _ q4 _ (@Tropic.Mag.weak q3 _ q4 q22 q14 _ q52 q18 _
     (@Tropic.spot_intro q3 _ 8 q18 19 rfl rfl) (Classical.byContradiction q86) q44 (@Tropic.Mag.twoMark q3 q4)) _ (@Tropic.Mag.weak q3 _ q4 q22 q18 _ (@Tropic.spot_intro q3 _ 8 q18 19 rfl rfl) q20 _ (@Tropic.spot_intro q3 _ 5 q20 19
     (@Eq.refl (Scale.R G) q20) rfl) q145 q88 (@Tropic.Mag.twoMark q3 q4))) :); have q171 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q169) _ q170 :); have q172 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q10 q163 _ q171 (@Tropic.checked q3 _ _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q172 :)
   exact Classical.byContradiction q173)

theorem mask_avg {n : ℕˢ} (le : n ≤ N) :
    ravg (fun i : Bank => if hval i < n then (1:G.R) else 0) =
      pool.cash G * G.res n := by
  rw [Deck.bank_avg _ (by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                            ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N) J) ‹Plot x›))) (legal_auto n J))) (legal_auto 1 J) (legal_auto 0 J))]; congr 1
  let f (i : Bank) : ℝˢ := if hval i < n then 1 else 0
  rw [show (fun i => _ ) = (fun i => G.res (f i)) by
    funext i; unfold f; split <;> (first
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := Scale.res G 1
                                      let q3 := Scale.R.val q2
                                      have q4 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 1) q3))
                                      have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                      let q10 := Tropic.Step.one q9
                                      have q11 := Iff.refl (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q3)))
                                      have q12 := Tropic.Op.impApp _ _ (@Scale.res_approx G 1) (@Scale.R.mod G 1)
                                      have q13 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 (Tropic.Op.sub q9 q10 q3)) (Iff.refl (¬Grow (Scale.v G) 1 (1 - q3))) q12
                                      have q14 := @Iff.mpr _ (¬Tropic.Cmp q9 (Scale.v G) q10 (Tropic.Op.sub q9 q10 q3)) q11 q13
                                      have q16 := fun (q1 : ¬1 = q2) => have q6 := (fun (q5 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 1) q3) => q1 (Iff.mpr (@RTrop.eq G 1 q2) q5) :); have q7 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 1 q2)
                                        (Iff.mpr q4 q6) :); (@Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q3))))
                                                               (@Iff.refl _) q7 q14 :)
                                      exact Classical.byContradiction q16)
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := Scale.res G 0
                                      let q3 := Scale.R.val q2
                                      have q4 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q3))
                                      have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                      have q10 := Iff.refl (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q3)))
                                      have q11 := @Iff.mp _ (@Not (@Tropic.Cmp q9 (Scale.v G) (Tropic.Step.one q9) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q3))) (@Iff.refl _)
                                        (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Scale.R.mod G _))
                                      have q12 := @Iff.mpr _ (@Not (@Tropic.Cmp q9 (Scale.v G) (Tropic.Step.one q9) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q3))) q10 q11
                                      have q14 := fun (q1 : ¬0 = q2) => have q6 := (fun (q5 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q3) => q1 (Iff.mpr (@RTrop.eq G 0 q2) q5) :); have q7 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2)
                                        (Iff.mpr q4 q6) :); (@Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q3))))
                                                               (@Iff.refl _) q7 q12 :)
                                      exact Classical.byContradiction q14)),
    Scale.sum_res (by unfold f; exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                        ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N) J) ‹Plot x›))) (legal_auto n J))) (legal_auto 1 J) (legal_auto 0 J)) (by
                                           intro i; unfold f; split <;> (first
                                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                                            rename_i qi1 _
                                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                            let q4 := Tropic.Step.one q3
                                                                            let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                                            let q7 := Q 510000000
                                                                            have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _
                                                                              (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
                                                                            have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
                                                                            have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _
                                                                              (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                                                                            exact Classical.byContradiction q12)
                                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                            have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                            have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                                            exact Classical.byContradiction q6)))]
  congr 1
  unfold f
  (suffices q0 : ∀ {x6 : ℕ}, ∀ (capture : ℕ), (x6 ≤ capture) → ∀ (x9 : Finite (Fin capture)), @Eq ℝ (@FMeasure.eval (Fin capture) (@FMeasure.count (Fin capture) (@Finset.univ (Fin capture) (@Fintype.ofFinite (Fin capture)
     (HFinset.univ._proof_1 ⟨⟨PUnit.unit, Fin capture⟩, x9⟩)))) (fun (i : Fin capture) => @ite ℝ (i.val < x6) (Classical.propDecidable (i.val < x6)) 1 0)) (Nat.cast x6) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := instHFiniteHFin N
      let q16 := HMeasure.count (HFinset.univ Bank)
      let q17 : (NSA.Obj.El (Arr Bank (fixed ℝ))) := opackOn (HFinset.pred (HMeasure.supp q16)) fun i => if hval i < n then 1 else 0
      have q21 := @HMeasure.count._proof_1 Bank (HFinset.univ Bank)
      have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q56 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 506000000) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q7 :); have q55 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin
        (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q4 q5 q9))) :);
        have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q11 :); have q53 := (fun (q13 : Reidx q9.stage) (q14 : ∀ (i : ShelfModel.Sample), Finite (Fin (q4 (q9.run (q13.run i))))) => have q18 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q4 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q5 q9) q13) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q4 (q9.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q19 :);
        have q22 := (@Transfer.Prog.models_assumeProof q13.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bank) q15 (fun i =>
        ⟨PUnit.unit, Fin (q4 (q9.run (q13.run i)))⟩) q14 q20 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q15) _ q22 :); have q24 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        Finset ρ.2) (HFinset Bank) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bank) (HFinset.univ Bank) (fun i => ⟨PUnit.unit, Fin (q4 (q9.run (q13.run i)))⟩) (fun (i : ShelfModel.Sample) =>
        @Finset.univ (Fin (q4 (q9.run (q13.run i)))) (Fintype.ofFinite (Fin (q4 (q9.run (q13.run i)))))) q20 q23 :); have q25 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure Bank)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bank) q16 (fun i => ⟨PUnit.unit, Fin (q4 (q9.run (q13.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (Fin (q4 (q9.run
        (q13.run i)))) (@Finset.univ (Fin (q4 (q9.run (q13.run i)))) (Fintype.ofFinite (Fin (q4 (q9.run (q13.run i))))))) q20 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q24) :); have q43 := (fun (q26 : NSA.Obj.El Bank) (q27 : Reidx q13.stage)
        (q28 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q13.run (q27.run i))))) (q29 : Rep q27.stage q26 q28) => have q30 := (@ite_internal (fixed ℝ) (hval q26 < n) (LinearOrder.toDecidableLT (hval q26) n) 1 0 :);
        have q31 := (@icond._proof_1 (fixed ℝ) (truthData (hval q26 < n)) 1 0 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q27.stage)
        (@Transfer.tr_std q27.stage Type ℝ) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q4 (q9.run (q13.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q9) q13) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ q26 _ q28 q33 q29 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N q26) _ q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q26) _ (fun i => (q28 i).val) (@Transfer.Prog.models_empty q27.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
        (q9.run (q13.run (q27.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q13) q27) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Prop)
        (fixed Prop) _ (truthData (hval q26 < n)) _ (fun i => (q28 i).val < q2 (q9.run (q13.run (q27.run i)))) q32 (Transfer.rep_truthData _ _ q38) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ 1 _ (fun i =>
        1) q39 (@Transfer.tr_std q27.stage ℝ 1) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℝ) _ 0 _ (fun i => 0) q40 (@Transfer.tr_std q27.stage ℝ 0) :); (Transfer.rep_rewrite _ _ _ q30 _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q41) :) :); have q44 := (opackOn_rep Bank _ (fun i => if hval i < n then 1 else 0) _ _ (fun (i : ShelfModel.Sample) => fun (x34 : Fin (q4 (q9.run (q13.run i)))) => @ite ℝ (x34.val < q2 (q9.run
        (q13.run i))) (Classical.propDecidable (x34.val < q2 (q9.run (q13.run i)))) 1 0) q19 (@Transfer.tr_std q13.stage Type ℝ) q43 (HFinset.pred (HMeasure.supp q16)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
        (Arr Bank (fixed ℝ)) _ q17 _ (fun (i : ShelfModel.Sample) => fun (x34 : Fin (q4 (q9.run (q13.run i)))) => @ite ℝ (x34.val < q2 (q9.run (q13.run i))) (Classical.propDecidable (x34.val < q2 (q9.run (q13.run i)))) 1 0) q25 q44 :);
        have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 Bank q16 q17) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q13.run i)))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q9) q13) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q47 :); have q49 := (Transfer.tr_eq _ _ (hsum fun
        (i : NSA.Obj.El Bank) => if hval i < n then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) (hnatCast n) _ _ q46 q48 :); have q51 := (fun (q50 : ShelfModel.Sample) => q0 _ (q10 (q13.run q50)) (q14 q50) :);
        (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q49 q51) :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin N)) _ (Transfer.tr_fact (IsHFinite Bank) _ q12) q53 :) :); (Transfer.dischargeProof _ _ _ le _ q8 q55 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q58 :)
      exact Transfer.doneClose _ _ q60); clear n le f; intro n capture le capture)
  rw [FMeasure.eval_count]
  rename_i k
  convert show (∑ i : Fin k, if i.val < n then (1:ℝ) else 0) = n from by
    simp [Fin.card_filter_val_lt,min_eq_right le]

/-- An atom at the head of an almost constant tail
can be replaced by whole-bank average when prefix portion negligible. -/
theorem prefix_avg {f : Bank → G.R} (lf : Legal f)
    (m : ∀ i, f i ≼ₐ[jGoal G] 1)
    (i : Bank) (p : (hval i : ℝˢ) ≼ₐ[Q 505000000] 1)
    (eq : ∀ k, hval i ≤ hval k → f i =ₐ[jGoal G] f k) :
    f i =ₐ[jGoal G] ravg f := by
  obtain ⟨u,max⟩ := Legal.exists_max (f:=fun j => |f j - f i|) (by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_abs J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (lf J) ‹Plot x›)) (legal_auto (f i) J)))
  let w (j : Bank) : G.R := if hval j < hval i then 1 else 0
  have a : ravg f - f i ≤ₐ[jGoal G] |f u - f i| * ravg w := by
    unfold w; (suffices q0 : ∀ (i_1 : NSA.Obj.El Bank), AlmostLE (jGoal G) (f i_1 - f i) (|f u - f i| * if hval i_1 < hval i then 1 else 0) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q4 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Bank) (q3 : Plot q2) => Plot.app (lf q1) q3
                  have q5 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q4
                  have q6 := instHFiniteHFin N
                  let q7 := HDist.measure (HDist.unif Bank)
                  have q8 := @Scale.Small.testable _ _ (@instSmallBankOfDeep _ qi1)
                  have q9 := @HMeasure.slim_of_testable _ q7 q8
                  have q10 := @instModMassMeasure Bank G (HDist.unif Bank)
                  have q11 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval q7) (fun i => f i) q5
                  have q12 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q9) (f i) rfl
                  have q19 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                  have q26 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El Bank) (q15 : Plot q14) => have q16 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q13 :); have q18 := (fun
                    (q17 : NSA.Obj.El q13.obj) => @hval._proof_1 N (q14 q17) :); have q20 := (@legal_auto _ _ _ q19 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N) q13 :); have q21 := (Transfer.Prog.plot_push _
                    (fun ρ => Fin ρ.2) q20 q15 :); have q22 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q14 i)) q16 (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q21) :); have q23 := (@legal_auto _ _ _ (instAllLegalEl
                    (fixed ℕ)) (hval i) q13 :); have q24 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q22 q23) :);
                    (@plot_ite _ _ _ _ _ (fun i_1 => LinearOrder.toDecidableLT (hval (q14 i_1)) (hval i)) _ _ q24 (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q13) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q13) :)
                  have q27 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 =>
                    if hval i_1 < hval i then 1 else 0) q26
                  have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval q7) (fun i_1 => if hval i_1 < hval i then 1 else 0) q27
                  have q29 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (jGoal G) 1
                  have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q9 q10 _ (@instSupportSupp Bank q7)
                  have q31 := @Scale.instIsStrictOrderedRingR G
                  have q32 := @instDisplayRElRexpectOfNat _ G _ q9
                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (jGoal G)) _ _ _ _ (Sums.sub _ q11 q12) (Sums.mul_left _ (|f u - f i|) q28) q29 q0))
    intro k
    rcases lt_or_ge (hval k) (hval i) with h|h
    · rw [if_pos h]; (set_option backward.isDefEq.respectTransparency false in
                      let q2 := f k - f i
                      let q3 := |f u - f i|
                      have q4 := @Scale.instIsStrictOrderedRingR G
                      let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                      let q6 := q2 - q3 * 1
                      let q7 := Max.max q6 0
                      let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
                      let q9 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3 * 1) fun h => q3) (Tropic.fork q5 2 (fun h => q6) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                                        Tropic.Op.sub q5 q7 q6))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q7) (Tropic.fork q5 6 (fun h => q8) fun h => Tropic.Step.zero q5)) (Tropic.fork q5 8 (fun h =>
                        Tropic.Op.sub q5 |q2| q2) (Tropic.fork q5 9 (fun h => |q2|) fun h => Tropic.Op.sub q5 |q2| q3))) }
                      have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 2 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q9 0 (q3 * 1) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q9 3 q2 23 rfl rfl) (Tropic.Op.subRow q5 q2 (q3 * 1))
                      have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q9 4 _ 23 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q9 5 q7 23 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
                      have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                      let q13 := Tropic.Step.one q5
                      have q14 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q5 q3 q13 (q3 * 1) rfl) (Tropic.Op.oneRow q5)
                      have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q9 0 (q3 * 1) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q9 1 q3 23 rfl rfl) _ _ q14
                      have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 8 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q9 3 q2 23 rfl rfl) _ _
                        (@Tropic.spot_intro q5 q9 9 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ q2))) _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 10 _ 23 rfl rfl) q3 _ (Tropic.spot_intro q5 q9 1 q3 23 rfl rfl) _ _
                        (@Tropic.spot_intro q5 q9 9 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ q3))
                      have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 6 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 7 _ 23 rfl rfl) q7 _
                        (Tropic.spot_intro q5 q9 5 q7 23 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) _ q16
                      have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q12) _ q17
                      have q19 := Tropic.spot_intro q5 q9 7 (Tropic.Step.zero q5) 23 rfl rfl
                      have q20 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q5))
                      have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q18) (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q19 q20)
                      have q24 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (@Tropic.spot_intro q5 q9 6 q8 23 rfl rfl) _ _ q19 q7 _ (Tropic.spot_intro q5 q9 5 q7 23 rfl rfl)
                        (@Tropic.Op.subRow q5 q7 _)))
                      have q26 := Tropic.Lin.ofGood _ _ false q7 false _ _ q19 rfl
                      have q32 := fun (q30 : Tropic.Good q5 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q30)
                      have q41 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 |q2| q3)) (Tropic.Op.leSub q5 (|q2|) q3) (max k)
                      have q42 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q9 10 _ 23 rfl rfl) q41
                      have q43 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q9 8 _ 23 rfl rfl) (Tropic.Op.maxX q5 q2 (Tropic.Op.neg q5 q2))
                      have q44 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q42
                      have q51 := fun (q1 : ¬AlmostLE (jGoal G) q2 (q3 * 1)) => have q29 := (fun (q28 : ¬Tropic.Cmp q5 (Scale.res G (Q 505000000)) q13 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
                        (Classical.byContradiction q29) q32 :); have q35 := (fun (q23 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q7 q8) => have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q9 6 q8 23 rfl rfl) q23 :);
                        have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q26 (Tropic.Pack.spot (Nat.pow 23 6)) q25 :); (Tropic.Lin.finish q5 q9 false q7 false (Tropic.Pack.spot (Nat.pow 23 5))
                        (Tropic.spot_intro q5 q9 5 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q5 q9 _ 23 rfl rfl) q33 :) :);
                        have q38 := (fun (q22 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q36 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q22 :); (Tropic.Step.cmp_link _ _ _ _
                        (Classical.byContradiction q35) q33 q36 :) :); have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
                        (@Tropic.spot_intro q5 q9 4 _ 23 rfl rfl) q39 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q40 _ q44 :); have q49 := (fun (q46 : Tropic.Good q5 true true q8) =>
                        have q47 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q46 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 q47 :) :);
                        (Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 23 6)) (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot
                           (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))))
                           (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 23 10)))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q45) 0 (@Tropic.checked q5 q9 _ 23 rfl rfl) q49 :)
                      exact Classical.byContradiction q51)
    · rw [if_neg h.not_gt]; (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Scale.instIsStrictOrderedRingR G
                             let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                             let q4 := Tropic.Step.one q3
                             have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.res G (Q 505000000)) q4 (f i - f k)) (@Iff.refl _) (eq _ h)
                             let q7 := f k - f i - |f u - f i| * 0
                             let q8 := Max.max q7 0
                             let q9 := Tropic.Op.sub q3 q8 (Tropic.Step.zero q3)
                             have q10 := Tropic.Op.flipMul q3 (|f u - f i|) (Tropic.Step.zero q3) (|f u - f i| * 0) rfl
                             have q11 := Tropic.Op.scaleMul _ _ _ _ _ _ q10 (Tropic.Op.zeroRow q3)
                             let q12 : (Tropic.Basis q3) := { base := 21, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => f i - f k) (Tropic.fork q3 1 (fun h => q4) fun h => q8)) (Tropic.fork q3 3 (fun h => q9)
                                                                (Tropic.fork q3 4 (fun h => f k - f i) fun h => f i))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => f k) (Tropic.fork q3 7 (fun h => |f u - f i| * 0) fun h => |f u - f i|))
                               (Tropic.fork q3 9 (fun h => q7) (Tropic.fork q3 10 (fun h => Tropic.Op.sub q3 q8 q7) fun h => Tropic.Step.zero q3))) }
                             have q13 := Tropic.spot_intro q3 q12 7 (|f u - f i| * 0) 21 rfl rfl
                             have q14 := Tropic.spot_intro q3 q12 8 (|f u - f i|) 21 rfl rfl
                             have q15 := Tropic.spot_intro q3 q12 4 (f k - f i) 21 rfl rfl
                             have q16 := Tropic.Op.subRow q3 (f k - f i) (|f u - f i| * 0)
                             have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q12 9 q7 21 rfl rfl) _ _ q13 _ _ q15 q16
                             have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ q11) _ (Tropic.Lin.rzNeg _ _ _ q17)
                             have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 21 rfl rfl) _ _
                               (@Tropic.spot_intro q3 _ 6 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ q18
                             have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 q9 _ (@Tropic.spot_intro q3 q12 3 q9 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 11 _ 21 rfl rfl) q8 _
                               (@Tropic.spot_intro q3 q12 2 q8 21 rfl rfl) (@Tropic.Op.subRow q3 q8 _))) _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 0 _ 21 rfl rfl) _ _
                               (@Tropic.spot_intro q3 q12 6 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 5 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                             have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 10 _ 21 rfl rfl) q7 _ (Tropic.spot_intro q3 q12 9 q7 21 rfl rfl) q8 _ (@Tropic.spot_intro q3 q12 2 q8 21 rfl rfl)
                               (@Tropic.Op.subRow q3 q8 q7)) _ q20
                             have q22 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
                             have q23 := Tropic.spot_intro q3 q12 11 (Tropic.Step.zero q3) 21 rfl rfl
                             have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q3))
                             have q25 := Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q23 q24)
                             let q28 := Tropic.Step.two q3
                             have q29 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 q9 _ (@Tropic.spot_intro q3 q12 3 q9 21 rfl rfl) _ _ q23 q8 _ (Tropic.spot_intro q3 q12 2 q8 21 rfl rfl)
                               (@Tropic.Op.subRow q3 q8 _)))
                             have q31 := Tropic.Lin.ofGood _ _ false q8 false _ _ q23 rfl
                             have q43 := Tropic.spot_intro q3 q12 0 (f i - f k) 21 rfl rfl
                             have q53 := Tropic.Mag.rootMark q3 (Scale.res G (Q 505000000))
                             have q56 := Tropic.checked q3 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
                             have q58 := fun (q1 : ¬AlmostLE (jGoal G) (f k - f i) (|f u - f i| * 0)) => have q34 := (fun (q33 : ¬Tropic.Cmp q3 (Scale.res G (Q 505000000)) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :);
                               have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q5) :); have q37 := (fun (q27 : ¬Tropic.Cmp q3 q28 q8 q9) =>
                               have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q12 3 q9 21 rfl rfl) q27 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 11)) q31 (Tropic.Pack.spot
                               (Nat.pow 21 3)) q30 :); (Tropic.Lin.finish q3 q12 false q8 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q3 q12 2 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11))
                               (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q3 q12 _ 21 rfl rfl) q35 :) :); have q40 := (fun (q26 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q8 q7)) =>
                               have q38 := (Tropic.Op.maxComp q3 q7 (Tropic.Step.zero q3) q26 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q38 :) :); have q41 := (Tropic.Step.of_zero _ _ true
                               (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q3 q12 10 _ 21 rfl rfl) q41 :); have q48 := (fun (q45 : Tropic.Good q3 true true q9) =>
                               have q46 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q3 q7 (Tropic.Step.zero q3)) q45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q46 :) :); have q50 := (fun
                               (q6 : ¬Tropic.Promo q3 false q9 (f i - f k)) => have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q42 (Tropic.Pack.spot (Nat.pow 21 0))
                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q6) :); (Tropic.Lin.finish q3 q12 true q9 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q3 _ 3 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 8)) 0))) (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))))) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q44) 0 (@Tropic.checked q3 q12 _ 21 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_cmp _ _ _ _
                               (Classical.byContradiction q50) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 1 q4 21 rfl rfl) _ _
                               (Tropic.spot_intro q3 q12 2 q8 21 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q5) q53 :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q3 q12 _ _
                               (@Tropic.Mag.weak q3 q12 _ q28 q8 _ (Tropic.spot_intro q3 q12 2 q8 21 rfl rfl) q9 _ (Tropic.spot_intro q3 q12 3 q9 21 rfl rfl) (Classical.byContradiction q37) q35 (@Tropic.Mag.twoMark q3 _)) _
                               (@Tropic.Mag.weak q3 q12 _ q28 q9 _ (Tropic.spot_intro q3 q12 3 q9 21 rfl rfl) _ _ q43 q51 q52 (@Tropic.Mag.twoMark q3 _))) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _
                               (Tropic.spot_intro q3 q12 1 q4 21 rfl rfl) q5 (Tropic.Step.cmp_link _ q28 _ _ q51 q52) _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :)
                             exact Classical.byContradiction q58)
  have b : f i - ravg f ≤ₐ[jGoal G] |f u - f i| * ravg w := by
    unfold w; (suffices q0 : ∀ (i_1 : NSA.Obj.El Bank), AlmostLE (jGoal G) (f i - f i_1) (|f u - f i| * if hval i_1 < hval i then 1 else 0) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q1 := @Scale.Small.testable _ _ (@instSmallBankOfDeep _ qi1)
                  have q2 := instHFiniteHFin N
                  let q3 := HDist.measure (HDist.unif Bank)
                  have q4 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q3 q1)
                  have q8 := fun (q5 : Probe) (q6 : NSA.Obj.El q5.obj → NSA.Obj.El Bank) (q7 : Plot q6) => Plot.app (lf q5) q7
                  have q9 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q8
                  have q10 := @HMeasure.slim_of_testable _ q3 q1
                  have q11 := @instModMassMeasure Bank G (HDist.unif Bank)
                  have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval q3) (fun i => f i) q9
                  have q13 := Sums.sub _ (@Display.probability _ _ _ _ _ _ q4 (f i) rfl) q12
                  have q20 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                  have q27 := fun (q14 : Probe) (q15 : NSA.Obj.El q14.obj → NSA.Obj.El Bank) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q14 :); have q19 := (fun
                    (q18 : NSA.Obj.El q14.obj) => @hval._proof_1 N (q15 q18) :); have q21 := (@legal_auto _ _ _ q20 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N) q14 :); have q22 := (Transfer.Prog.plot_push _
                    (fun ρ => Fin ρ.2) q21 q16 :); have q23 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q15 i)) q17 (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q22) :); have q24 := (@legal_auto _ _ _ (instAllLegalEl
                    (fixed ℕ)) (hval i) q14 :); have q25 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q23 q24) :);
                    (@plot_ite _ _ _ _ _ (fun i_1 => LinearOrder.toDecidableLT (hval (q15 i_1)) (hval i)) _ _ q25 (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q14) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q14) :)
                  have q28 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 =>
                    if hval i_1 < hval i then 1 else 0) q27
                  have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval q3) (fun i_1 => if hval i_1 < hval i then 1 else 0) q28
                  have q30 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (jGoal G) 1
                  have q31 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportSupp Bank q3)
                  have q32 := @Scale.instIsStrictOrderedRingR G
                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (jGoal G)) _ _ _ _ q13 (Sums.mul_left _ (|f u - f i|) q29) q30 q0))
    intro k
    rcases lt_or_ge (hval k) (hval i) with h|h
    · rw [if_pos h]; (set_option backward.isDefEq.respectTransparency false in
                      let q2 := |f u - f i|
                      have q3 := @Scale.instIsStrictOrderedRingR G
                      let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                      let q5 := f i - f k - q2 * 1
                      let q6 := Max.max q5 0
                      let q7 := Tropic.Op.sub q4 q6 (Tropic.Step.zero q4)
                      let q8 : (Tropic.Basis q4) := { base := 33, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => f i - f k) (Tropic.fork q4 1 (fun h => f k) fun h => f i)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                                                        q2 * 1) fun h => q2) (Tropic.fork q4 5 (fun h => q5) fun h => Tropic.Op.sub q4 q6 q5))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => q6) fun h => q7)
                        (Tropic.fork q4 9 (fun h => Tropic.Step.zero q4) fun h => f k - f i)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Op.neg q4 (f k - f i)) fun h => Tropic.Op.sub q4 |f k - f i| (Tropic.Op.neg q4
                        (f k - f i))) (Tropic.fork q4 13 (fun h => |f k - f i|) fun h => Tropic.Op.sub q4 |f k - f i| q2))) }
                      have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 0 (f i - f k) 33 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 (f k) 33 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 (f i) 33 rfl rfl) (Tropic.Op.subRow q4 (f i) (f k))
                      let q10 := Tropic.Step.one q4
                      have q11 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q4 q2 q10 (q2 * 1) rfl) (Tropic.Op.oneRow q4)
                      have q12 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q8 3 (q2 * 1) 33 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 q2 33 rfl rfl) _ _ q11
                      have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q12
                      have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q5 _ (@Tropic.spot_intro q4 q8 5 q5 33 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 (q2 * 1) 33 rfl rfl) _ _ (Tropic.spot_intro q4 q8 0
                        (f i - f k) 33 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 6 _ 33 rfl rfl) q5 _ (@Tropic.spot_intro q4 q8 5 q5 33 rfl rfl) q6 _
                        (@Tropic.spot_intro q4 q8 7 q6 33 rfl rfl) (@Tropic.Op.subRow q4 q6 q5))
                      have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q7 _ (@Tropic.spot_intro q4 q8 8 q7 33 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 9 _ 33 rfl rfl) q6 _
                        (@Tropic.spot_intro q4 q8 7 q6 33 rfl rfl) (@Tropic.Op.subRow q4 q6 _))) _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 10 _ 33 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2
                        (f i) 33 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 (f k) 33 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                      have q16 := Tropic.spot_intro q4 q8 11 (Tropic.Op.neg q4 (f k - f i)) 33 rfl rfl
                      have q17 := Tropic.spot_intro q4 q8 10 (f k - f i) 33 rfl rfl
                      have q18 := Tropic.spot_intro q4 q8 9 (Tropic.Step.zero q4) 33 rfl rfl
                      have q19 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 (Tropic.Op.negRow q4 (f k - f i))
                      have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 12 _ 33 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q4 q8 13 _ 33 rfl rfl)
                        (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 14 _ 33 rfl rfl) q2 _ (Tropic.spot_intro q4 q8 4 q2 33 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 13 _ 33 rfl rfl)
                        (@Tropic.Op.subRow q4 _ q2))
                      have q21 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                      have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14) _ q21
                      have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q4))
                      have q24 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q23) 2
                      have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q22) _ q24
                      have q28 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q7 _ (@Tropic.spot_intro q4 q8 8 q7 33 rfl rfl) _ _ q18 q6 _ (Tropic.spot_intro q4 q8 7 q6 33 rfl rfl)
                        (@Tropic.Op.subRow q4 q6 _)))
                      have q30 := Tropic.Lin.ofGood _ _ false q6 false _ _ q18 rfl
                      have q36 := fun (q34 : Tropic.Good q4 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q34)
                      have q45 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 |f k - f i| q2)) (Tropic.Op.leSub q4 (|f k - f i|) q2) (max k)
                      have q46 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q4 q8 14 _ 33 rfl rfl) q45
                      have q47 := Tropic.Op.maxY q4 (f k - f i) (Tropic.Op.neg q4 (f k - f i))
                      have q48 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q4 q8 12 _ 33 rfl rfl) q47
                      have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 12)) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q46
                      have q56 := fun (q1 : ¬AlmostLE (jGoal G) (f i - f k) (q2 * 1)) => have q33 := (fun (q32 : ¬Tropic.Cmp q4 (Scale.res G (Q 505000000)) q10 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :);
                        have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q36 :); have q39 := (fun (q27 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q7) => have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                        (Tropic.spot_intro q4 q8 8 q7 33 rfl rfl) q27 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 9)) q30 (Tropic.Pack.spot (Nat.pow 33 8)) q29 :); (Tropic.Lin.finish q4 q8 false q6 false
                        (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q4 q8 7 q6 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0
                        (@Tropic.checked q4 q8 _ 33 rfl rfl) q37 :) :); have q42 := (fun (q26 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) => have q40 := (Tropic.Op.maxComp q4 q5 (Tropic.Step.zero q4) q26 :);
                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q37 q40 :) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                        (@Tropic.spot_intro q4 q8 6 _ 33 rfl rfl) q43 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) q44 _ q49 :); have q54 := (fun (q51 : Tropic.Good q4 true true q7) =>
                        have q52 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 q5 (Tropic.Step.zero q4)) q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q37 q52 :) :);
                        (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 33 8)) (@Tropic.spot_intro _ _ 8 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus
                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 4)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
                           (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8))
                           (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 2)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 33 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))))))
                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 9)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 33 14)))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q50) 0 (@Tropic.checked q4 q8 _ 33 rfl rfl) q54 :)
                      exact Classical.byContradiction q56)
    · rw [if_neg h.not_gt]; (set_option backward.isDefEq.respectTransparency false in
                             let q2 := f i - f k
                             have q3 := @Scale.instIsStrictOrderedRingR G
                             let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                             let q5 := Tropic.Step.one q4
                             have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.res G (Q 505000000)) q5 q2) (@Iff.refl _) (eq _ h)
                             let q8 := q2 - |f u - f i| * 0
                             let q9 := Max.max q8 0
                             let q10 := Tropic.Op.sub q4 q9 (Tropic.Step.zero q4)
                             have q11 := Tropic.Op.flipMul q4 (|f u - f i|) (Tropic.Step.zero q4) (|f u - f i| * 0) rfl
                             have q12 := Tropic.Op.scaleMul _ _ _ _ _ _ q11 (Tropic.Op.zeroRow q4)
                             let q13 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => q5) (Tropic.fork q4 2 (fun h => q9) fun h => q10)) (Tropic.fork q4 5
                               (Tropic.fork q4 4 (fun h => |f u - f i| * 0) fun h => |f u - f i|) (Tropic.fork q4 6 (fun h => q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q9 q8) fun h => Tropic.Step.zero q4))) }
                             have q14 := Tropic.spot_intro q4 q13 4 (|f u - f i| * 0) 15 rfl rfl
                             have q15 := Tropic.spot_intro q4 q13 5 (|f u - f i|) 15 rfl rfl
                             have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 6 q8 15 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q4 q13 0 q2 15 rfl rfl) (Tropic.Op.subRow q4 q2 (|f u - f i| * 0))
                             have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ q12) _ (Tropic.Lin.rzNeg _ _ _ q16)
                             have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 7 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q4 q13 6 q8 15 rfl rfl) q9 _ (@Tropic.spot_intro q4 q13 2 q9 15 rfl rfl)
                               (@Tropic.Op.subRow q4 q9 q8)) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q10 _ (@Tropic.spot_intro q4 q13 3 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 8 _ 15 rfl rfl) q9 _
                               (@Tropic.spot_intro q4 q13 2 q9 15 rfl rfl) (@Tropic.Op.subRow q4 q9 _)))
                             have q19 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                             have q20 := Tropic.spot_intro q4 q13 8 (Tropic.Step.zero q4) 15 rfl rfl
                             have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q4))
                             have q22 := Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q20 q21)
                             let q26 := Tropic.Step.two q4
                             have q27 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q10 _ (@Tropic.spot_intro q4 q13 3 q10 15 rfl rfl) _ _ q20 q9 _ (Tropic.spot_intro q4 q13 2 q9 15 rfl rfl)
                               (@Tropic.Op.subRow q4 q9 _)))
                             have q29 := Tropic.Lin.ofGood _ _ false q9 false _ _ q20 rfl
                             have q50 := Tropic.Mag.rootMark q4 (Scale.res G (Q 505000000))
                             have q53 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                             have q55 := fun (q1 : ¬AlmostLE (jGoal G) q2 (|f u - f i| * 0)) => have q32 := (fun (q31 : ¬Tropic.Cmp q4 (Scale.res G (Q 505000000)) q5 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :);
                               have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q35 := (fun (q25 : ¬Tropic.Cmp q4 q26 q9 q10) =>
                               have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 3 q10 15 rfl rfl) q25 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 8)) q29 (Tropic.Pack.spot
                               (Nat.pow 15 3)) q28 :); (Tropic.Lin.finish q4 q13 false q9 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q4 q13 2 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
                               (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl) q33 :) :); have q38 := (fun (q24 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q9 q8)) =>
                               have q36 := (Tropic.Op.maxComp q4 q8 (Tropic.Step.zero q4) q24 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 q36 :) :); have q39 := (Tropic.Step.of_zero _ _ true
                               (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q13 7 _ 15 rfl rfl) q39 :); have q45 := (fun (q42 : Tropic.Good q4 true true q10) =>
                               have q43 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q4 q8 (Tropic.Step.zero q4)) q42 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 q43 :) :); have q47 := (fun
                               (q7 : ¬Tropic.Promo q4 true q10 q2) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q2 15 rfl rfl) q7 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 15 0))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q40 :); (Tropic.Lin.finish q4 q13 true q10 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q4 _ 3 q10 15 rfl rfl)
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                               (Nat.pow 15 5)) 0))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.spot (Nat.pow 15 8)))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q41) 0
                               (@Tropic.checked q4 q13 _ 15 rfl rfl) q45 :) :); have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 :);
                               have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q9 15 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q6) q50 :);
                               have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q26 q9 _ (Tropic.spot_intro q4 q13 2 q9 15 rfl rfl) q10 _ (Tropic.spot_intro q4 q13 3 q10 15 rfl rfl)
                               (Classical.byContradiction q35) q33 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q26 q10 _ (Tropic.spot_intro q4 q13 3 q10 15 rfl rfl) q2 _ (Tropic.spot_intro q4 q13 0 q2 15 rfl rfl) q48 q49
                               (@Tropic.Mag.twoMark q4 _))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 15 rfl rfl) q6
                               (Tropic.Step.cmp_link _ q26 _ _ q48 q49) _ q52 q53 :); (Tropic.Mag.finish _ _ q54 :)
                             exact Classical.byContradiction q55)
  have c : ravg w ≺ₐ[jGoal G] 1 := by
    unfold w; rw [mask_avg (by (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), i.val ≤ capture from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2
                                     (q4.run i))) (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                     have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N i) _ q8 :); have q10 := (Transfer.Prog.models_push _
                                     (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q4.run i)) q10
                                     (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2 (q4.run q13)) (q5 q13) :);
                                     (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                     (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                   exact Transfer.doneClose _ _ q20); clear i p eq max w a b; intro capture i); omega)]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 : (Hy ℝ) := hnatCast (hval i)
     let q3 := cash pool G * Scale.res G q2
     have q4 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Q 506000000
     let q8 := Tropic.Step.one q6
     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 509000000) q8) (@Iff.refl _) (Q_gap q4)
     have q10 := Tropic.Step.cmp_link q6 (Scale.v polish) (Q 509000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
     let q11 := Tropic.Step.two q6
     let q12 := Q 505000000
     let q13 := Tropic.Mag.join q6 q11 q12
     let q14 := Tropic.Mag.join q6 q13 q7
     let q15 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 (Q 509000000)) (Scale.v G)
     have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q15)
     have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
     let q18 := Scale.R.val (Scale.res G q12)
     let q19 := q12 - q18
     let q20 := Tropic.Step.cost q6 q18
     let q21 := pool.val
     let q22 := Scale.R.val (Scale.res G q21)
     let q23 := Scale.R.val (Scale.res G q2)
     let q24 := Scale.R.val (cash pool G) * q23
     let q25 := Tropic.Op.mul q6 q21 q7
     let q26 := q2 - q23
     let q27 := q21 - q22
     let q28 := Tropic.Step.cost q6 (Scale.v polish)
     have q29 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h =>
                                           q7) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000)
                                           (Tropic.fork q6 8 (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13
       (fun h => q24) fun h => q2))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h => Scale.v polish)))) }) 2
       (Tropic.Step.cost q6 q12) 19 rfl rfl
     have q30 := Tropic.Mag.marked _ _ _ _ _ q29 (Tropic.Mag.rightMark _ _ _ _ q17)
     let q32 := Tropic.Step.zero q6
     have q34 := fun (q31 : Tropic.Good q6 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q32 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q12 true q31)
     have q35 := Tropic.Mag.weak _ _ _ q11 _ _ (@Tropic.spot_intro q6 _ 1 q12 19 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q6 q12) q34 (Tropic.Mag.leftMark _ _ _ _ q17)
     have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q30 _ q35)
     have q37 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h =>
                                           q7) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000)
                                           (Tropic.fork q6 8 (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13
       (fun h => q24) fun h => q2))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h =>
       Scale.v polish)))) }) 0 q8 19 rfl rfl
     have q38 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h =>
                                           q7) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000)
                                           (Tropic.fork q6 8 (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13
       (fun h => q24) fun h => q2))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h =>
       Scale.v polish)))) }) 1 q12 19 rfl rfl
     have q39 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q12 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q40 := Tropic.checked q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h => q7)
                                        fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000) (Tropic.fork q6 8
                                        (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13 (fun h => q24) fun h => q2)))
       (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h => Scale.v polish)))) }) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) 19 rfl rfl
     have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q38 q39 q10 _ q36 q40
     have q42 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 506000000 rfl
     have q43 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 q8) (@Iff.refl _) (Q_gap q42)
     have q44 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h =>
                                           q7) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000)
                                           (Tropic.fork q6 8 (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13
       (fun h => q24) fun h => q2))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h =>
       Scale.v polish)))) }) 3 q7 19 rfl rfl
     have q45 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h =>
                                           q7) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000)
                                           (Tropic.fork q6 8 (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13
       (fun h => q24) fun h => q2))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h => Scale.v polish)))) }) 4
       (Tropic.Step.cost q6 q7) 19 rfl rfl
     have q46 := Tropic.Mag.weak _ _ _ q11 _ _ q44 _ _ q45 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.leftMark _ _ _ _ q17)
     have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q15 q7 _ (@Tropic.spot_intro q6 _ 4 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 q15 q13 q7 (Tropic.Mag.leftMark _ _ _ _ q16))) _ q46
     have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q15 _ (@Tropic.Mag.ofOne q6 _ _ q37)) _ q47
     have q49 := Tropic.checked q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h => q7)
                                        fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000) (Tropic.fork q6 8
                                        (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13 (fun h => q24) fun h => q2)))
       (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h => Scale.v polish)))) }) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) 19 rfl rfl
     have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q44 q43 q10 _ q48 q49
     have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q15 _ (@Tropic.Mag.ofOne q6 _ _ q37)) _ (@Tropic.Mag.plus q6 _ q15 _ (@Tropic.Mag.marked q6 _ q15 _ _ (@Tropic.spot_intro q6 _ 6 _ 19 rfl rfl)
       (@Tropic.Mag.rightMark q6 q15 q14 _ q16)) _ (@Tropic.Mag.weak q6 _ q15 q11 _ _ (@Tropic.spot_intro q6 _ 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 19 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q9)
       (Tropic.Mag.leftMark _ _ _ _ q17)))
     have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ (@Tropic.spot_intro q6 _ 5 _ 19 rfl rfl) q9 q10 _ q51 (@Tropic.checked q6 _ _ 19 rfl rfl)
     have q53 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q50) q52
     have q54 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q55 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q54)
     have q56 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 19 rfl rfl) _ _ q37 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q55) (@Tropic.Mag.rightMark q6 q15 _ _ (Tropic.Mag.rootMark q6 q15))
     have q57 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h =>
                                           q7) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000)
                                           (Tropic.fork q6 8 (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13
       (fun h => q24) fun h => q2))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h => Scale.v polish)))) }) 7
       (Q 510000000) 19 rfl rfl
     have q58 := Tropic.checked q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h => q7)
                                        fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000) (Tropic.fork q6 8
                                        (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13 (fun h => q24) fun h => q2)))
       (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h => Scale.v polish)))) }) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) 19 rfl rfl
     have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q57 q55 q10 _ q56 q58
     have q62 := fun (q60 : ¬Tropic.Cmp q6 (Scale.v G) q12 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q15 _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q59) (@Tropic.Mag.forceOut q6 _ q15 _ q8 _ q37 q12 _ q38 q60 q10 _ q36 q40))
     have q63 := Tropic.Op.impApp _ _ (@Scale.res_approx G q12) (Classical.byContradiction q62)
     have q64 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 q19) (@Iff.refl _) q63
     have q71 := fun (q67 : Tropic.Promo q6 true q12 q19) => have q68 := (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q67) q34 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 8 q19 19 rfl rfl) _ _ q37 q64 q68 _ (@Tropic.Mag.plus q6 _ q15 _ (@Tropic.Mag.strong q6 _ q15 q11 q8 _ q37 q12 _ q38 q39 q10) _ (@Tropic.Mag.weak q6 _ q15 q11 q12 _ q38 q19 _
       (@Tropic.spot_intro q6 _ 8 q19 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q67) q34 (Tropic.Mag.leftMark _ _ _ _ q17))) (@Tropic.checked q6 _ _ 19 rfl rfl) :); have q70 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q53 q59) q69 :); (Tropic.Mag.finish _ _ q70 :)
     let q72 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q73 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q72
     let q74 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q73 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q75 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q73
     have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q77 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q76 q75
     have q78 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q18) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q18) q77
     have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q80 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     have q81 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q79 q76 q80
     have q82 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q6 q12 true q19 q74 q78 q71) q81
     have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q85 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q72)
     have q86 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q76 q85
     have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q91 := fun (q66 : ¬Tropic.Promo q6 true q12 q18) => have q83 := (Tropic.X.D.lack q6 q12 true q18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q18) q66 :); have q87 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q83 q84) q82 q86 :); have q89 := (Tropic.X.D.doneNeg _ _ _ _ _ q87
       (Tropic.X.NF.atom q6 q12) q88 :); (@Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q32 q12) (@And.left _ _ (@Q_large _)) q89 :)
     have q95 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
     have q96 := Tropic.Mag.marked _ _ _ _ _ q29 (Tropic.Mag.rightMark _ _ _ _ q95)
     have q97 := Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.weak q6 _ q14 q11 q12 _ q38 _ _ q29 (Tropic.Step.cost_lb q6 q12) q34 (@Tropic.Mag.leftMark q6 q14 q11 q12 q95))
     have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q37)) _ q97
     have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q38 q39 q10 _ q98 q40
     have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q37)) _ (@Tropic.Mag.plus q6 _ q14 _ (@Tropic.Mag.marked q6 _ q14 q7 _ q45 (@Tropic.Mag.rightMark q6 q14 q13 q7
       (Tropic.Mag.rootMark q6 q14))) _ (@Tropic.Mag.weak q6 _ q14 q11 q7 _ q44 _ _ q45 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q43) (@Tropic.Mag.leftMark q6 q14 q11 q12 q95)))
     have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q44 q43 q10 _ q100 q49
     have q104 := fun (q102 : Tropic.Good q6 false false q28) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q102)
     have q111 := fun (q94 : Tropic.Cmp q6 q11 q28 q8) => have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 19 q28 19 rfl rfl) _ _ q37 q94 q104 (Tropic.Mag.leftMark _ _ _ _ q95) :); have q106 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q37))) _ q105 :); have q107 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 19 q28 19 rfl rfl) _ q106
       (@Tropic.checked q6 _ _ 19 rfl rfl) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 19 rfl rfl) _ _ q37 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q107 :);
       have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ (@Tropic.spot_intro q6 _ 5 _ 19 rfl rfl) q9 q10 _ q108 (@Tropic.checked q6 _ _ 19 rfl rfl) :); have q110 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q99 q101) q109 :); (Tropic.Mag.finish _ _ q110 :)
     have q112 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h =>
                                            q7) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000)
                                            (Tropic.fork q6 8 (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13
       (fun h => q24) fun h => q2))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h =>
       Scale.v polish)))) }) 19 q28 19 rfl rfl
     have q113 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h =>
                                            q7) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000)
                                            (Tropic.fork q6 8 (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13
       (fun h => q24) fun h => q2))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h => Scale.v polish)))) }) 20
       (Scale.v polish) 19 rfl rfl
     have q114 := Tropic.Mag.weak _ _ _ q11 _ _ q112 _ _ q113 (Tropic.Step.cost_ub _ _ q111) q104 (Tropic.Mag.leftMark _ _ _ _ q17)
     have q115 := Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.weak q6 _ q15 _ _ _ q113 q8 _ q37 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q6 q11 q28 _ (Tropic.Step.cost_ub _ _ q111) q104) (@Tropic.Mag.rightMark q6 q15 q14 _ q16))
     have q116 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q15 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q37))) _ q115
     have q117 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 19 q28 19 rfl rfl) _ q116 (@Tropic.checked q6 _ _ 19 rfl rfl)
     have q121 := fun (q93 : ¬Tropic.Cmp q6 (Scale.v G) q21 q8) => have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 15 q21 19 rfl rfl) _ _ q37 (And.right (cost pool)) (Tropic.Step.cmp_z _ _ _ _ q93) q117 :);
       have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ (@Tropic.spot_intro q6 _ 15 q21 19 rfl rfl) q93 q10 _ q118 (@Tropic.checked q6 _ _ 19 rfl rfl) :); have q120 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q53 q59) q119 :); (Tropic.Mag.finish _ _ q120 :)
     have q122 := Tropic.Op.impApp _ _ (@Scale.res_approx G q21) (Classical.byContradiction q121)
     have q123 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 q27) (@Iff.refl _) q122
     have q131 := fun (q129 : ¬Tropic.Cmp q6 (Scale.v G) q2 q8) => have q130 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q59) (@Tropic.Mag.forceOut q6 _ q15 _ q8 _ q37 q2 _
       (@Tropic.spot_intro q6 _ 14 q2 19 rfl rfl) q129 q10 _ (@Tropic.Mag.weak q6 _ q15 q12 q2 _ (@Tropic.spot_intro q6 _ 14 q2 19 rfl rfl) q8 _ q37 p (@Tropic.Step.cmp_z q6 _ q2 q8 q129) (Tropic.Mag.rightMark _ _ _ _ q17))
       (@Tropic.checked q6 _ _ 19 rfl rfl)) :); (Tropic.Mag.finish _ _ q130 :)
     have q132 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q131)
     have q133 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 q26) (@Iff.refl _) q132
     have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q13 q12 _ q29 (@Tropic.Mag.rightMark q6 q13 q11 q12 (@Tropic.Mag.rootMark q6 q13))) _ (@Tropic.Mag.weak q6 _ q13 q11 q12 _ q38 _ _ q29 (Tropic.Step.cost_lb q6 q12) q34
       (@Tropic.Mag.leftMark q6 q13 q11 q12 (@Tropic.Mag.rootMark q6 q13)))
     have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q13 _ (@Tropic.Mag.ofOne q6 _ _ q37)) _ q136
     have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q38 q39 q10 _ q137 q40
     have q142 := fun (q140 : Tropic.Good q6 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q140)
     have q146 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h =>
                                            q7) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000)
                                            (Tropic.fork q6 8 (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13
       (fun h => q24) fun h => q2))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h =>
       Scale.v polish)))) }) 9 q20 19 rfl rfl
     have q148 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q11 q11 q18 _ (@Tropic.spot_intro q6 _ 10 q18 19 rfl rfl) q20 _ q146 (@Tropic.Step.cost_lb q6 q18) (@Tropic.Step.cmp_link q6 q11 q12 q18 (@Tropic.Step.promo_cmp q6 q12 q18 _
       (Classical.byContradiction q91)) q34) (Tropic.Mag.rootMark q6 q11)) _ (@Tropic.Mag.weak q6 _ q11 q11 q12 _ q38 q18 _ (@Tropic.spot_intro q6 _ 10 q18 19 rfl rfl) (@Tropic.Step.promo_cmp q6 q12 q18 _
       (Classical.byContradiction q91)) q34 (Tropic.Mag.rootMark q6 q11))
     have q150 := fun (q139 : Tropic.Cmp q6 q11 q20 q8) => have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 9 q20 19 rfl rfl) _ _ q37 q139 q142 (Tropic.Mag.rootMark q6 q11) :); have q144 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q37))) _ q143 :); have q145 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 9 q20 19 rfl rfl) _ q144
       (@Tropic.checked q6 _ _ 19 rfl rfl) :); have q147 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q37)) _ (Tropic.Mag.marked _ _ _ _ _ q146 q145) :);
       have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q38 q39 q10 _ (Tropic.Mag.plus _ _ _ _ q147 _ q148) (@Tropic.checked q6 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q149 :)
     have q151 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q13)
     have q152 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 3 (fun h =>
                                            q7) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 7 (fun h => Q 510000000)
                                            (Tropic.fork q6 8 (fun h => q19) fun h => q20)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => q22) (Tropic.fork q6 12 (fun h => q23) (Tropic.fork q6 13
       (fun h => q24) fun h => q2))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q25) fun h => q26)) (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q28) fun h =>
       Scale.v polish)))) }) 10 q18 19 rfl rfl
     have q153 := Tropic.Mag.weak _ _ _ q11 _ _ q146 _ _ q152 (Tropic.Step.cost_ub _ _ q150) q142 q151
     have q154 := Tropic.Mag.plus _ _ _ _ q153 _ (@Tropic.Mag.marked q6 _ q13 q12 _ q29 (@Tropic.Mag.rightMark q6 q13 q11 q12 (Tropic.Mag.rootMark q6 q13)))
     have q161 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q13)
     have q174 := fun (q172 : ¬Tropic.Good q6 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q32 q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q172)
     have q175 := Tropic.Step.prod_sign q6 q21 q7 q25 (@Eq.refl (Hy ℝ) q25) false false (And.left (cost pool)) (Classical.byContradiction q174)
     have q177 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q178 : (Hy ℝ) := hnatCast N
     have q179 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q180 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q21 _ _ _ 1 q179
     have q181 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 rfl
     let q182 := q178⁻¹
     have q183 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q184 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q178 _ _ _ 1 q183
     have q185 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q184 rfl
     have q186 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q187 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q181 q185 q186
     have q188 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q6 q178 (Tropic.Op.sub q6 q21 q182))
     have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q190 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q191 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q190
     have q192 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q189 q191
     have q193 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q21 q182) (Tropic.X.NF.atom q6 q21) (Tropic.X.NF.atom q6 q182) q192
     have q194 := Tropic.X.NF.mul _ q178 _ (Tropic.Op.mul q6 q178 (Tropic.Op.sub q6 q21 q182)) _ _ _ q188 (Tropic.X.NF.atom q6 q178) q193 q187
     have q195 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q6 q178 _ _ q188 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q21 q182) pool_val))
     have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q197 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q198 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q196 q197 q80
     have q199 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q194 q195) q198
     have q200 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6))))))
     let q202 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q203 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q202
     have q204 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q21 _ _ _ 1 q203
     have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q204 rfl
     have q206 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q207 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q21 _ _ _ 1 q206
     have q208 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q207 rfl
     have q209 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) q202)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q210 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q205 q208 q209
     have q211 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q6 q21 (Tropic.Op.sub q6 q178 q7))
     have q212 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q202 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q213 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q214 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q212 q213
     have q215 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q178 q7) (Tropic.X.NF.atom q6 q178) (Tropic.X.NF.atom q6 q7) q214
     have q216 := Tropic.X.NF.mul _ q21 _ (Tropic.Op.mul q6 q21 (Tropic.Op.sub q6 q178 q7)) _ _ _ q211 (Tropic.X.NF.atom q6 q21) q215 q210
     have q217 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q6 q21 _ _ q211 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q178 q7) (@QN_cast _)))
     let q218 := Tropic.Op.mul q6 q178 q182
     have q219 := @Eq.refl (Hy ℝ) (@Tropic.Op.mul q6 (Tropic.Op.sub q6 q218 q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q220 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q184 rfl
     have q221 := Tropic.X.NF.mul q6 q178 q182 q218 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Eq.refl (Hy ℝ) q218) (Tropic.X.NF.atom q6 q178)
       (Tropic.X.NF.atom q6 q182) q220
     have q222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q223 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q224 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q222 q223
     have q225 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q218 q8) q221 (Tropic.X.NF.one q6) q224
     have q226 := @Eq.refl (Hy ℝ) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q227 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q228 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q227 rfl
     have q229 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6))))
     have q230 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q229 (@Eq.refl Bool true)
     have q231 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q232 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q228 q230 q231
     have q233 := Tropic.X.NF.mul _ _ _ _ _ _ _ q219 q225 q226 q232
     have q235 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q178 q7) (@QN_cast _))
     have q236 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q238 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q239 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q202)
     have q240 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q238 q239
     have q244 := fun (q234 : ¬Tropic.Cmp q6 q11 q7 q178) => have q237 := (Tropic.X.D.small q6 true q7 true q178 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q178) q234 :); have q241 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q237 q236) (Tropic.X.D.good _ _ q7 _ _ _ q215 q235) q240 :);
       have q242 := (Tropic.X.D.doneNeg _ _ _ _ _ q241 (Tropic.X.NF.atom q6 q7) q212 :); (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q32 q7) (@And.left _ _ (@Q_large _)) q242 :)
     have q245 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q244) (Tropic.Step.cmp_z _ _ _ _ q43)
     have q246 := Tropic.X.clearEq q6 q178 q182 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) rfl q245
     have q247 := Tropic.Step.of_zero _ (@Tropic.Op.mul q6 (Tropic.Op.sub q6 q218 q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) true q246
     have q248 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q249 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q222 q248 q80
     have q250 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q233 q247) q249
     have q251 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21
       (nat_lit 1) q202)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q252 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) q202)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))))
     have q253 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q251 q252
     have q254 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q216 q217) q250 q253
     have q255 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q178 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q256 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) q202))
     have q257 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q255 q256
     have q258 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) q202))
     have q259 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q248 q257 q258
     have q260 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q222 q259 q258
     have q261 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 rfl
     have q262 := Tropic.X.NF.mul q6 q21 q7 q25 q190 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q202) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21
       (nat_lit 1) q202)) (@Eq.refl (Hy ℝ) q25) (Tropic.X.NF.atom q6 q21) (Tropic.X.NF.atom q6 q7) q261
     have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) q202) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q273 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q275 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q273
     have q276 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q277 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q276 q275
     have q278 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q23) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q23) q277
     have q280 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q281 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q280 q276 q80
     have q282 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q283 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q280 q282
     have q300 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q301 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q300 q191
     have q302 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q21 q22) (Tropic.X.NF.atom q6 q21) (Tropic.X.NF.atom q6 q22) q301
     have q304 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q305 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q304 q300 q80
     have q306 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q307 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q304 q306
     have q320 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q321 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q88 q320
     have q327 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91)
     have q329 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q15 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q37))) _ (@Tropic.Mag.scaleLB q6 _ q15 q18 _ q146)
     have q333 := fun (q1 : ¬Much (jGoal G) q3 1) => have q126 := (fun (q125 : ¬Grow (jGoal G) 1 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q125) :); have q127 := (@Iff.mp _ (Tropic.Cmp q6 q18 q8 q24) (@RTrop.grow G (jGoal G) 1 q3)
       (Classical.byContradiction q126) :); have q160 := (fun (q158 : Tropic.Good q6 false false q23) => Tropic.Step.cmp_link _ _ _ _ q127 q10 (Tropic.Step.prod_right q6 q22 q23 q24 rfl q158) :); have q166 := (fun
       (q164 : Tropic.Good q6 false false q22) => Tropic.Step.cmp_link _ _ _ _ q127 q10 (Tropic.Step.prod_left q6 q22 q23 q24 rfl q164) :); have q313 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q15 _ (@Tropic.Mag.negUnit q6 _ _
       (@Tropic.Mag.ofOne q6 _ _ q37))) _ (@Tropic.Mag.ofUnit q6 _ q15 _ (@Tropic.Mag.ofMul q6 _ q22 _ (@Tropic.spot_intro q6 _ 11 q22 19 rfl rfl) q23 _ (@Tropic.spot_intro q6 _ 12 q23 19 rfl rfl) q24 _
       (@Tropic.spot_intro q6 _ 13 q24 19 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q18 q8 q24 q127 q10))) :); have q318 := (fun (q92 : Tropic.Cmp q6 q11 q18 q12) => have q155 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q6 _ q13 q11 q12 _ q38 _ _ q29 (Tropic.Step.cost_lb q6 q12) q34 q151) _ (@Tropic.Mag.weak q6 _ q13 q11 q18 _ q152 q12 _ q38 q92 (@Tropic.Step.cmp_link q6 q11 q12 q18 (@Tropic.Step.promo_cmp q6 q12 q18 _
       (Classical.byContradiction q91)) q34) q151) :); have q156 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 9 q20 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q154 _ q155) (@Tropic.checked q6 _ _ 19 rfl rfl) :);
       have q157 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (@Tropic.spot_intro q6 _ 13 q24 19 rfl rfl) q127 q10 q156 :); have q289 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.weak q6 _ q15 q11 q18 _ q152 q12 _ q38 q92
       (@Tropic.Step.cmp_link q6 q11 q12 q18 (@Tropic.Step.promo_cmp q6 q12 q18 _ (Classical.byContradiction q91)) q34) (Tropic.Mag.leftMark _ _ _ _ q17)) :); have q290 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q15 _
       (@Tropic.Mag.weak q6 _ q15 q11 q20 _ q146 q18 _ q152 (Tropic.Step.cost_ub _ _ q150) q142 (Tropic.Mag.leftMark _ _ _ _ q17)) _ q30) _ q289 :); have q291 := (Tropic.Mag.forceMark _ _ _ _ _ q146 _ q290 (@Tropic.checked q6 _ _ 19 rfl
       (@Eq.refl Bool true)) :); have q292 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (@Tropic.spot_intro q6 _ 13 q24 19 rfl rfl) q127 q10 q291 :); have q293 := (Tropic.Mag.plus _ _ _ _ q292 _
       (@Tropic.Mag.strong q6 _ q15 q12 q8 _ q37 q7 _ q44 q43 q10) :); have q294 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q15 _ (@Tropic.Mag.ofMul q6 _ q22 _ (@Tropic.spot_intro q6 _ 11 q22 19 rfl rfl) q23 _
       (@Tropic.spot_intro q6 _ 12 q23 19 rfl rfl) q24 _ (@Tropic.spot_intro q6 _ 13 q24 19 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q18 q8 q24 q127 q10))) _ q293 :); have q298 := (fun (q128 : Tropic.Cmp q6 q11 q22 q21) =>
       have q167 := (Tropic.Step.prod_nz q6 q21 q7 q25 rfl (Tropic.Step.cmp_link _ _ _ _ q128 q166) (Tropic.Step.cmp_z _ _ _ _ q43) :); have q168 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q6 _ 15 q21 19 rfl rfl) _ _ q44 _ _
       (@Tropic.spot_intro q6 _ 16 q25 19 rfl rfl) rfl q167 :); have q169 := (Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q168) :); have q170 := (Tropic.Mag.plus _ _ _ _ q169 _ (@Tropic.Mag.weak q6 _ q13 q11 q22 _
       (@Tropic.spot_intro q6 _ 11 q22 19 rfl rfl) q21 _ (@Tropic.spot_intro q6 _ 15 q21 19 rfl rfl) q128 q166 q151) :); have q266 := (fun (q171 : ¬Tropic.Cmp q6 q11 q25 q8) => have q176 := (Tropic.X.D.small _ true _ true q8 _
       (Tropic.X.NF.one q6) q171 :); have q201 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q176 q177) q199 q200 :); have q264 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q201 q254 q260) q262 q263 :);
       (Tropic.Step.prod_nz q6 q21 q7 q25 (@Eq.refl (Hy ℝ) q25) (Tropic.Step.cmp_link _ _ _ _ q128 q166) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.sign_zero _ _ q175 q264) :) :); have q267 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 16 q25 19 rfl rfl) _ _ q37 (Classical.byContradiction q266) q167 q151 :); have q272 := (fun (q135 : Tropic.Cmp q6 q11 q23 q2) => have q162 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 14 q2 19 rfl rfl) _ _ q37 p (Tropic.Step.cmp_link _ _ _ _ q135 q160) q161 :); have q163 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q13 _ (@Tropic.Mag.ofMul q6 _ q22 _
       (@Tropic.spot_intro q6 _ 11 q22 19 rfl rfl) q23 _ (@Tropic.spot_intro q6 _ 12 q23 19 rfl rfl) q24 _ (@Tropic.spot_intro q6 _ 13 q24 19 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q18 q8 q24 q127 q10))) _
       (Tropic.Mag.plus _ _ _ _ q157 _ q162) :); have q268 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q13 q11 q23 _ (@Tropic.spot_intro q6 _ 12 q23 19 rfl rfl) q2 _
       (@Tropic.spot_intro q6 _ 14 q2 19 rfl rfl) q135 q160 q151) _ q267 :); have q269 := (Tropic.Mag.plus _ _ _ _ q163 _ (Tropic.Mag.plus _ _ _ _ q170 _ q268) :); have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q44 q43 q10 _ q269
       (@Tropic.checked q6 _ _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q270) :) :); have q274 := (Tropic.X.D.small q6 false q23 false q2 q273 (Tropic.X.NF.atom q6 q2) q272 :);
       have q287 := (fun (q134 : ¬Tropic.Cmp q6 q11 q23 q26) => have q279 := (Tropic.X.D.small q6 false q23 true q26 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q273 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q278 q134 :); have q284 := (Tropic.X.D.plus _ _ _ _ _ _ q274 (Tropic.X.D.negate _ _ _ _ _ q279 q281) q283 :);
       have q285 := (Tropic.X.D.donePos _ _ _ _ q284 (Tropic.X.NF.atom q6 q23) :); (Tropic.Step.cmp_link _ _ _ _ q127 q10 (Tropic.Step.prod_right q6 q22 q23 q24 rfl q285) :) :); have q288 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q287) q160 :); have q295 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q15 _ (@Tropic.Mag.ofUnit q6 _ q15 _ (Tropic.Mag.negUnit _ _ _ q168)) _ (@Tropic.Mag.weak q6 _ q15 q11 q22 _
       (@Tropic.spot_intro q6 _ 11 q22 19 rfl rfl) q21 _ (@Tropic.spot_intro q6 _ 15 q21 19 rfl rfl) q128 q166 (Tropic.Mag.leftMark _ _ _ _ q17))) _ (@Tropic.Mag.plus q6 _ q15 _ (@Tropic.Mag.weak q6 _ q15 q11 q23 _
       (@Tropic.spot_intro q6 _ 12 q23 19 rfl rfl) q26 _ (@Tropic.spot_intro q6 _ 17 q26 19 rfl rfl) (Classical.byContradiction q287) q160 (Tropic.Mag.leftMark _ _ _ _ q17)) _ (@Tropic.Mag.weak q6 _ q15 q11 q25 _
       (@Tropic.spot_intro q6 _ 16 q25 19 (@Eq.refl (Hy ℝ) q25) rfl) q8 _ q37 (Classical.byContradiction q266) q167 (Tropic.Mag.leftMark _ _ _ _ q17))) :); have q296 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 17 q26 19 rfl rfl) _ _ q37 q133 q288 _ (Tropic.Mag.plus _ _ _ _ q294 _ q295) (@Tropic.checked q6 _ _ 19 rfl (@Eq.refl Bool true)) :); have q297 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q53 q59) q296 :); (Tropic.Mag.finish _ _ q297 :) :); have q299 := (Tropic.X.D.small q6 false q22 false q21 q190 (Tropic.X.NF.atom q6 q21) q298 :); have q311 := (fun (q124 : ¬Tropic.Cmp q6 q11 q22 q27) =>
       have q303 := (Tropic.X.D.small q6 false q22 true q27 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q190 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q302 q124 :); have q308 := (Tropic.X.D.plus _ _ _ _ _ _ q299 (Tropic.X.D.negate _ _ _ _ _ q303 q305) q307 :); have q309 := (Tropic.X.D.donePos _ _ _ _ q308
       (Tropic.X.NF.atom q6 q22) :); (Tropic.Step.cmp_link _ _ _ _ q127 q10 (Tropic.Step.prod_left q6 q22 q23 q24 rfl q309) :) :); have q312 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q311) q166 :);
       have q314 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q15 _ q23 _ (@Tropic.spot_intro q6 _ 12 q23 19 rfl rfl) q8 _ q37 (@Tropic.X.G.upper q6 _ q23 (@XRTrop.val G _) (@Eq.refl Bool true)) q160 (@Tropic.Mag.rightMark q6 q15 _ _
       (Tropic.Mag.rootMark q6 q15))) _ (@Tropic.Mag.weak q6 _ q15 q11 q22 _ (@Tropic.spot_intro q6 _ 11 q22 19 rfl rfl) q27 _ (@Tropic.spot_intro q6 _ 18 q27 19 rfl rfl) (Classical.byContradiction q311) q166
       (Tropic.Mag.leftMark _ _ _ _ q17)) :); have q315 := (Tropic.Mag.plus _ _ _ _ q313 _ (Tropic.Mag.plus _ _ _ _ q292 _ q314) :); have q316 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 18 q27 19 rfl rfl) _ _ q37 q123 q312 _ q315 (@Tropic.checked q6 _ _ 19 rfl (@Eq.refl Bool true)) :); have q317 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q59) q316 :);
       (Tropic.Mag.finish _ _ q317 :) :); have q319 := (Tropic.X.D.small q6 true q18 true q12 q73 (Tropic.X.NF.atom q6 q12) q318 :); have q325 := (fun (q65 : ¬Tropic.Promo q6 false q18 q19) => have q322 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q319 q79) (Tropic.X.D.lack _ _ _ _ _ q78 q65) q321 :); have q323 := (Tropic.X.D.doneNeg _ _ _ _ _ q322 (Tropic.X.NF.atom q6 q18) q76 :); (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q91) q323 :) :); have q326 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q325) :); have q328 := (Tropic.Step.cmp_link _ q11 _ _ q326 (Tropic.Step.cmp_link _ q11 _ _ q327 q34) :);
       have q330 := (Tropic.Mag.plus _ _ _ _ q329 _ (@Tropic.Mag.plus q6 _ q15 _ (@Tropic.Mag.weak q6 _ q15 q11 q20 _ q146 q18 _ q152 (Tropic.Step.cost_ub _ _ q150) q142 (Tropic.Mag.leftMark _ _ _ _ q17)) _
       (@Tropic.Mag.weak q6 _ q15 q11 q18 _ q152 q19 _ (@Tropic.spot_intro q6 _ 8 q19 19 rfl rfl) q326 (Tropic.Step.cmp_link _ q11 _ _ q327 q34) (Tropic.Mag.leftMark _ _ _ _ q17))) :); have q331 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 8 q19 19 rfl rfl) _ _ q37 q64 q328 _ q330 (@Tropic.checked q6 _ _ 19 rfl (@Eq.refl Bool true)) :); have q332 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q59) q331 :);
       (Tropic.Mag.finish _ _ q332 :)
     exact Classical.byContradiction q333)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := instHFiniteHFin N
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := f i - ravg f
   let q8 := f u - f i
   let q9 := |q8|
   let q10 := q9 * ravg w
   let q11 := ravg f - f i - q10
   let q12 := Max.max q11 0
   let q14 := Scale.res G (Q 505000000)
   have q16 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Tropic.Step.one q5) (ravg w)) (Iff.refl (¬Grow (jGoal G) 1 (ravg w))) c
   let q18 := q7 - q10
   let q19 := Max.max q18 0
   let q20 := Tropic.Op.sub q5 q19 q18
   let q21 := Tropic.Op.sub q5 q12 q11
   let q22 := Tropic.Op.neg q5 q8
   let q23 := Tropic.Op.sub q5 q9 q22
   let q24 := Tropic.Op.sub q5 q9 q8
   let q25 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q7) (Tropic.fork q5 2 (fun h => q20) (Tropic.fork q5 3 (fun h => Tropic.Step.one q5)
                                      fun h => ravg f))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => f i) (Tropic.fork q5 6 (fun h => ravg f - f i) fun h => q11)) (Tropic.fork q5 8 (fun h => q10) (Tropic.fork q5 9 (fun h => q21) fun h =>
                                      q18)))) (Tropic.fork q5 15 (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q19) fun h => Tropic.Op.sub q5 q19 (Tropic.Step.zero q5)) (Tropic.fork q5 13 (fun h => Tropic.Step.zero q5) (Tropic.fork q5 14
     (fun h => ravg w) fun h => q9))) (Tropic.fork q5 18 (Tropic.fork q5 16 (fun h => f u) (Tropic.fork q5 17 (fun h => q8) fun h => q22)) (Tropic.fork q5 19 (fun h => q23) (Tropic.fork q5 20 (fun h => q24) fun h => Tropic.Op.sub q5 q12
     (Tropic.Step.zero q5))))) }
   have q26 := Tropic.spot_intro q5 q25 3 (Tropic.Step.one q5) 29 rfl rfl
   have q27 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Tropic.Step.one q5) q12) (@Iff.refl _) a
   have q30 := Tropic.checked q5 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))) 29 rfl rfl
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 4 (ravg f) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) (Tropic.Op.subRow q5 (f i) (ravg f))
   have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzPlus q5 q25 _ (@Tropic.Lin.radd q5 q25 _ _ (@Tropic.spot_intro q5 q25 6 _ 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 4
     (ravg f) 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q25 q11 _ (@Tropic.spot_intro q5 q25 7 q11 29 rfl rfl) q10 _ (@Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q25 6 _ 29 rfl rfl)
     (@Tropic.Op.subRow q5 _ q10)))
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q25 10 q18 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) (Tropic.Op.subRow q5 q7 q10)
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q25 _ (@Tropic.Lin.radd q5 q25 q21 _ (@Tropic.spot_intro q5 q25 9 q21 29 rfl rfl) q11 _ (@Tropic.spot_intro q5 q25 7 q11 29 rfl rfl) q12 _
     (Tropic.spot_intro q5 q25 0 q12 29 rfl rfl) (@Tropic.Op.subRow q5 q12 q11))) _ q36
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q25 _ (@Tropic.Lin.radd q5 q25 q20 _ (Tropic.spot_intro q5 q25 2 q20 29 rfl rfl) q18 _ (Tropic.spot_intro q5 q25 10 q18 29 rfl rfl) q19 _
     (@Tropic.spot_intro q5 q25 11 q19 29 rfl rfl) (@Tropic.Op.subRow q5 q19 q18))) _ (@Tropic.Lin.radd q5 q25 _ _ (@Tropic.spot_intro q5 q25 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q25 13 _ 29 rfl rfl) q19 _
     (@Tropic.spot_intro q5 q25 11 q19 29 rfl rfl) (@Tropic.Op.subRow q5 q19 _))
   have q39 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q38)
   have q40 := Tropic.spot_intro q5 q25 13 (Tropic.Step.zero q5) 29 rfl rfl
   have q41 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) (Tropic.Step.zero q5))
   have q48 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q26)
   have q50 := Tropic.Mag.ofUnit _ _ q14 _ q48
   have q60 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q25 _ (@Tropic.Lin.radd q5 q25 q8 _ (@Tropic.spot_intro q5 q25 17 q8 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 16
     (f u) 29 rfl rfl) (@Tropic.Op.subRow q5 _ _))) 2
   have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q25 18 q22 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 17 q8 29 rfl rfl) _ _ q40 (Tropic.Op.negRow q5 q8)
   have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q25 20 q24 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 17 q8 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) (Tropic.Op.subRow q5 q9 q8)
   have q63 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzNeg q5 q25 _ (@Tropic.Lin.radd q5 q25 q23 _ (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) q22 _ (Tropic.spot_intro q5 q25 18 q22 29 rfl rfl) q9 _
     (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) (@Tropic.Op.subRow q5 q9 q22)))
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q60 _ q61) _ q63
   have q65 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q5))
   have q66 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q64) (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q40 q65)
   have q75 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzNeg q5 q25 _ (@Tropic.Lin.radd q5 q25 q23 _ (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) q22 _ (Tropic.spot_intro q5 q25 18 q22 29 rfl rfl) q9 _
     (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) (@Tropic.Op.subRow q5 q9 q22)))
   have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q25 _ (@Tropic.Lin.radd q5 q25 q8 _ (Tropic.spot_intro q5 q25 17 q8 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 16
     (f u) 29 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q75
   have q77 := Tropic.Lin.ofZero _ _ false q9 _ q76
   have q78 := Tropic.Lin.ofGood _ _ false q9 false _ _ q40 rfl
   have q79 := Tropic.Lin.plus _ _ _ _ _ q77 (Tropic.Pack.spot (Nat.pow 29 13)) q78
   have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q25 _ (@Tropic.Lin.radd q5 q25 _ _ (@Tropic.spot_intro q5 q25 6 _ 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 4
     (ravg f) 29 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzNeg q5 q25 _ (@Tropic.Lin.radd q5 q25 q11 _ (@Tropic.spot_intro q5 q25 7 q11 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) _ _
     (@Tropic.spot_intro q5 q25 6 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ q10)))
   have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q25 _ q34) _ q112
   have q114 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q25 9 q21 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 7 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 0 q12 29 rfl rfl) (Tropic.Op.subRow q5 q12 q11)
   have q115 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzNeg q5 q25 _ (@Tropic.Lin.radd q5 q25 q20 _ (Tropic.spot_intro q5 q25 2 q20 29 rfl rfl) q18 _ (Tropic.spot_intro q5 q25 10 q18 29 rfl rfl) q19 _
     (@Tropic.spot_intro q5 q25 11 q19 29 rfl rfl) (@Tropic.Op.subRow q5 q19 q18)))
   have q116 := Tropic.Lin.rzPlus _ _ _ q113 _ (Tropic.Lin.rzPlus _ _ _ q114 _ q115)
   have q118 := Tropic.Lin.ofZero _ _ false q7 _ q116
   have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q25 _ (@Tropic.Lin.rzNeg q5 q25 _ q114) _ (@Tropic.Lin.radd q5 q25 _ _ (@Tropic.spot_intro q5 q25 21 _ 29 rfl rfl) _ _ q40 q12 _ (Tropic.spot_intro q5 q25 0 q12 29 rfl rfl)
     (@Tropic.Op.subRow q5 q12 _))) _ q115
   have q123 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q122)
   have q184 := Tropic.Lin.ofGood _ _ true q21 false _ _ (Tropic.spot_intro q5 q25 2 q20 29 rfl rfl) (Tropic.Op.maxX q5 q18 (Tropic.Step.zero q5))
   have q186 := Tropic.spot_intro q5 q25 21 (Tropic.Op.sub q5 q12 (Tropic.Step.zero q5)) 29 rfl rfl
   have q219 := Tropic.Lin.ofGood _ _ true q20 false _ _ (Tropic.spot_intro q5 q25 9 q21 29 rfl rfl) (Tropic.Op.maxX q5 q11 (Tropic.Step.zero q5))
   have q220 := Tropic.spot_intro q5 q25 12 (Tropic.Op.sub q5 q19 (Tropic.Step.zero q5)) 29 rfl rfl
   have q234 := Tropic.checked q5 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) 29 rfl rfl
   have q236 := fun (q1 : ¬AlmostEq (jGoal G) (f i) (ravg f)) => have q15 := (fun (q13 : ¬Tropic.Cmp q5 q14 (Tropic.Step.one q5) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q17 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q16) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q16)
     (Tropic.Mag.rootMark q5 q14) :); have q32 := (fun (q3 : Tropic.Cmp q5 q6 q7 q12) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 0 q12 29 rfl rfl) q3 q17
     (Tropic.Mag.twoMark q5 q14) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 0 q12 29 rfl rfl) _ _ q26 q27 (Tropic.Step.cmp_link _ _ _ _ q3 q17) _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :);
     (Tropic.Mag.finish _ _ q31 :) :); have q110 := (fun (q43 : Tropic.Cmp q5 q6 q7 q10) => have q47 := (fun (q45 : Tropic.Good q5 false false (ravg w)) => have q46 := (Tropic.Step.prod_right q5 q9 (ravg w) q10 rfl q45 :);
     (Tropic.Step.cmp_link _ _ _ _ q43 q17 q46 :) :); have q49 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.ofUnit q5 q25 q14 _ (@Tropic.Mag.ofMul q5 q25 q9 _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 14
     (ravg w) 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q6 q7 q10 q43 q17))) :); have q53 := (fun (q51 : Tropic.Good q5 false false q9) => Tropic.Step.cmp_link _ _ _ _ q43 q17
     (Tropic.Step.prod_left q5 q9 (ravg w) q10 rfl q51) :); have q58 := (fun (q44 : Tropic.Cmp q5 q6 q9 (f u)) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) _ _ q26 (m u)
     (Tropic.Step.cmp_link _ _ _ _ q44 q53) (Tropic.Mag.rootMark q5 q14) :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q5 q25 q14 _ (@Tropic.Mag.weak q5 q25 q14 q6 q9 _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) _ _
     (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) q44 q53 (Tropic.Mag.twoMark q5 q14)) _ (@Tropic.Mag.weak q5 q25 q14 q6 q7 _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) q43 q17
     (Tropic.Mag.twoMark q5 q14))) :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q49) _ q55 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 14 (ravg w) 29 rfl rfl) _ _ q26 q16 q47 _ q56
     (@Tropic.checked q5 q25 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q73 := (fun (q68 : Tropic.Cmp q5 q6 q9 (f i)) => have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) _ _ q26 (m i)
     (Tropic.Step.cmp_link _ _ _ _ q68 q53) (Tropic.Mag.rootMark q5 q14) :); have q70 := (Tropic.Mag.plus _ _ _ _ q69 _ (@Tropic.Mag.plus q5 q25 q14 _ (@Tropic.Mag.weak q5 q25 q14 q6 q9 _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) _ _
     (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) q68 q53 (Tropic.Mag.twoMark q5 q14)) _ (@Tropic.Mag.weak q5 q25 q14 q6 q7 _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) q43 q17
     (Tropic.Mag.twoMark q5 q14))) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q49) _ q70 :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 14 (ravg w) 29 rfl rfl) _ _ q26 q16 q47 _ q71
     (@Tropic.checked q5 q25 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q80 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) q73 :);
     have q81 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) q58 :); have q86 := (fun (q74 : ¬Tropic.Cmp q5 q6 q9 q23) => have q82 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) q74 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) q81 (Tropic.Pack.spot (Nat.pow 29 19)) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 29 5)) q80 _ q83 :); (Tropic.Lin.finish q5 q25 false q9 false (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot
     (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))))) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))
     (Tropic.Pack.spot (Nat.pow 29 19))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q84) 0 (@Tropic.checked q5 q25 _ 29 rfl rfl) q53 :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q53 :); have q90 := (fun
     (q67 : Tropic.Promo q5 false q23 (f i)) => have q88 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q67) q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) _ _
     (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) q73 q88 _ (@Tropic.Mag.plus q5 q25 q6 _ (@Tropic.Mag.weak q5 q25 q6 q6 q9 _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) q23 _ (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl)
     (Classical.byContradiction q86) q53 (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q25 q6 q6 q23 _ (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q67) q87 (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q25 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q25 5
     (f i) 29 rfl rfl) q90 :); have q92 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) q91 2 :); have q97 := (fun (q95 : ¬Tropic.Good q5 false false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q53
     (Tropic.Op.maxComp q5 q8 q22 q95) :); have q98 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q97) :); have q99 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q5 q25 20 q24 29 rfl rfl) q98 :); have q105 := (fun
     (q102 : Tropic.Good q5 true true q23) => have q103 := (Tropic.Step.sign_zero _ q23 (Tropic.Op.maxY q5 q8 q22) q102 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q53 q103 :) :); have q107 := (fun
     (q59 : ¬Tropic.Promo q5 true q23 (f u)) => have q93 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) q59 :); have q94 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 16))) q93 2 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _ q66 _ (Tropic.Lin.plus _ _ _ _ _ q92 _ q100) :);
     (Tropic.Lin.finish q5 q25 true q23 true (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18))
     (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 20)) (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))))
     (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 5)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) 2) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 20)))))) q101 0 (@Tropic.checked q5 q25 _ 29 rfl rfl) q105 :) :); have q108 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q107) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) q58 (Tropic.Step.cmp_link _ q6 _ _ q108 q87) _ (@Tropic.Mag.plus q5 q25 q6 _ (@Tropic.Mag.weak q5 q25 q6 q6 q9 _
     (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) q23 _ (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) (Classical.byContradiction q86) q53 (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q25 q6 q6 q23 _
     (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) q108 q87 (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q25 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :);
     have q117 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q25 0 q12 29 rfl rfl) q32 :); have q119 := (Tropic.Lin.plus _ _ _ _ _ q118 (Tropic.Pack.spot (Nat.pow 29 0)) q117 :); have q199 := (fun
     (q120 : Tropic.Cmp q5 q6 q7 q21) => have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 9 q21 29 rfl rfl) q120 q17 (Tropic.Mag.twoMark q5 q14) :); have q179 := (fun
     (q124 : Tropic.Promo q5 true q21 q10) => have q129 := (fun (q126 : Tropic.Good q5 false false (ravg w)) => have q127 := (Tropic.Step.prod_right q5 q9 (ravg w) q10 rfl q126 :); (Tropic.Step.cmp_link _ q6 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q124) (Tropic.Step.cmp_link _ _ _ _ q120 q17) q127 :) :); have q130 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.ofUnit q5 q25 q14 _ (@Tropic.Mag.ofMul q5 q25 q9 _
     (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 14 (ravg w) 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q6 q21 q10 (Tropic.Step.promo_cmp _ _ _ _ q124)
     (Tropic.Step.cmp_link _ _ _ _ q120 q17)))) :); have q134 := (fun (q131 : Tropic.Good q5 false false q9) => have q132 := (Tropic.Step.prod_left q5 q9 (ravg w) q10 rfl q131 :); (Tropic.Step.cmp_link _ q6 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q124) (Tropic.Step.cmp_link _ _ _ _ q120 q17) q132 :) :); have q140 := (fun (q125 : Tropic.Cmp q5 q6 q9 (f u)) => have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 16
     (f u) 29 rfl rfl) _ _ q26 (m u) (Tropic.Step.cmp_link _ _ _ _ q125 q134) (Tropic.Mag.rootMark q5 q14) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q135 _ q136) _ (@Tropic.Mag.plus q5 q25 q14 _
     (@Tropic.Mag.weak q5 q25 q14 q6 q21 _ (Tropic.spot_intro q5 q25 9 q21 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q124) (Tropic.Step.cmp_link _ _ _ _ q120 q17)
     (Tropic.Mag.twoMark q5 q14)) _ (@Tropic.Mag.weak q5 q25 q14 q6 q9 _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) q125 q134 (Tropic.Mag.twoMark q5 q14))) :);
     have q138 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q130) _ q137 :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 14 (ravg w) 29 rfl rfl) _ _ q26 q16 q129 _ q138
     (@Tropic.checked q5 q25 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :); have q147 := (fun (q143 : Tropic.Cmp q5 q6 q9 (f i)) => have q144 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q25 q14 _
     (@Tropic.Mag.weak q5 q25 q14 q14 _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) _ _ q26 (m i) (@Tropic.Step.cmp_link q5 q6 q9 _ q143 q134) (Tropic.Mag.rootMark q5 q14)) _ q136) _ (@Tropic.Mag.plus q5 q25 q14 _
     (@Tropic.Mag.weak q5 q25 q14 q6 q21 _ (Tropic.spot_intro q5 q25 9 q21 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q124) (Tropic.Step.cmp_link _ _ _ _ q120 q17)
     (Tropic.Mag.twoMark q5 q14)) _ (@Tropic.Mag.weak q5 q25 q14 q6 q9 _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) q143 q134 (Tropic.Mag.twoMark q5 q14))) :);
     have q145 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q130) _ q144 :); have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 14 (ravg w) 29 rfl rfl) _ _ q26 q16 q129 _ q145
     (@Tropic.checked q5 q25 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q146 :) :); have q149 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) q147 :);
     have q150 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) q140 :); have q155 := (fun (q148 : ¬Tropic.Cmp q5 q6 q9 q23) => have q151 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) q148 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) q150 (Tropic.Pack.spot (Nat.pow 29 19)) q151 :); have q153 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 29 5)) q149 _ q152 :); (Tropic.Lin.finish q5 q25 false q9 false (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot
     (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))))) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))
     (Tropic.Pack.spot (Nat.pow 29 19))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q153) 0 (@Tropic.checked q5 q25 _ 29 rfl rfl) q134 :) :); have q156 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q155) q134 :); have q159 := (fun
     (q142 : Tropic.Promo q5 false q23 (f i)) => have q157 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q142) q156 :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl) _ _
     (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) q147 q157 _ (@Tropic.Mag.plus q5 q25 q6 _ (@Tropic.Mag.weak q5 q25 q6 q6 q9 _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) q23 _ (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl)
     (Classical.byContradiction q155) q134 (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q25 q6 q6 q23 _ (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 5 (f i) 29 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q142) q156 (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q25 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q158 :) :); have q160 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q25 5
     (f i) 29 rfl rfl) q159 :); have q161 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) q160 2 :); have q166 := (fun (q164 : ¬Tropic.Good q5 false false q24) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q155) q134 (Tropic.Op.maxComp q5 q8 q22 q164) :); have q167 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q166) :); have q168 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _
     (Tropic.spot_intro q5 q25 20 q24 29 rfl rfl) q167 :); have q174 := (fun (q171 : Tropic.Good q5 true true q23) => have q172 := (Tropic.Step.sign_zero _ q23 (Tropic.Op.maxY q5 q8 q22) q171 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q155) q134 q172 :) :); have q176 := (fun (q141 : ¬Tropic.Promo q5 true q23 (f u)) => have q162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) q141 :);
     have q163 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) q162 2 :); have q169 := (Tropic.Lin.plus _ _ _ _ _ q163 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))) q168 :);
     have q170 := (Tropic.Lin.plus _ _ _ _ _ q66 _ (Tropic.Lin.plus _ _ _ _ _ q161 _ q169) :); (Tropic.Lin.finish q5 q25 true q23 true (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 16))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 20)) (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19))
     (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))))) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 5)) 2) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20)))))) q170 0 (@Tropic.checked q5 q25 _ 29 rfl rfl) q174 :) :); have q177 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q176) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) q140 (Tropic.Step.cmp_link _ q6 _ _ q177 q156) _
     (@Tropic.Mag.plus q5 q25 q6 _ (@Tropic.Mag.weak q5 q25 q6 q6 q9 _ (Tropic.spot_intro q5 q25 15 q9 29 rfl rfl) q23 _ (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) (Classical.byContradiction q155) q134 (@Tropic.Mag.rootMark q5 q6)) _
     (@Tropic.Mag.weak q5 q25 q6 q6 q23 _ (Tropic.spot_intro q5 q25 19 q23 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 16 (f u) 29 rfl rfl) q177 q156 (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q25 _ 29 rfl rfl) :);
     (Tropic.Mag.finish _ _ q178 :) :); have q180 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) q179 :); have q181 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 8))) q180 2 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q40 q41) _ q181 :); have q187 := (Tropic.Op.maxComp q5 q11 (Tropic.Step.zero q5)
     (Tropic.Step.cmp_link _ _ _ _ q120 q17) :); have q188 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q12 (Tropic.Step.zero q5)) true q187 :); have q193 := (fun (q191 : Tropic.Good q5 true true q21) =>
     have q192 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q5 q11 (Tropic.Step.zero q5)) q191 :); (Tropic.Step.cmp_link _ _ _ _ q120 q17 q192 :) :); have q195 := (fun (q121 : ¬Tropic.Promo q5 true q21 q19) =>
     have q183 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q25 11 q19 29 rfl rfl) q121 :); have q185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q183 (Tropic.Pack.spot
     (Nat.pow 29 2)) q184 :); have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q186 q188) _ q185 :); have q190 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q123 _ q182) _ q189 :); (Tropic.Lin.finish q5 q25 true q21 true (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.spot_intro q5 q25 9 q21 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 21)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 8))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.spot (Nat.pow 29 2))))) q190 0
     (@Tropic.checked q5 q25 _ 29 rfl rfl) q193 :) :); have q196 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q195) :); have q197 := (Tropic.Step.cmp_link _ q6 _ _ q196 (Tropic.Step.cmp_link _ _ _ _ q120 q17) :);
     have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 11 q19 29 rfl rfl) _ _ q26 (@Iff.mp _ _ (@Iff.refl _) b) q197 _ (@Tropic.Mag.plus q5 q25 q14 _ q28 _ (@Tropic.Mag.plus q5 q25 q14 _ q136 _
     (@Tropic.Mag.weak q5 q25 q14 q6 q21 _ (Tropic.spot_intro q5 q25 9 q21 29 rfl rfl) q19 _ (Tropic.spot_intro q5 q25 11 q19 29 rfl rfl) q196 (Tropic.Step.cmp_link _ _ _ _ q120 q17) (Tropic.Mag.twoMark q5 q14))))
     (@Tropic.checked q5 q25 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q198 :) :); have q200 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q25 9 q21 29 rfl rfl) q199 :); have q203 := (fun
     (q201 : Tropic.Cmp q5 q6 q7 q19) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q25 q14 q14 q19 _ (Tropic.spot_intro q5 q25 11 q19 29 rfl rfl) _ _ q26 (@Iff.mp _ _ (@Iff.refl _) b) (@Tropic.Step.cmp_link q5 q6 q7 q19 q201 q17) _
     (@Tropic.Mag.plus q5 q25 q14 _ q28 _ (@Tropic.Mag.weak q5 q25 q14 q6 q7 _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) q19 _ (Tropic.spot_intro q5 q25 11 q19 29 rfl rfl) q201 q17 (Tropic.Mag.twoMark q5 q14)))
     (@Tropic.checked q5 q25 _ 29 rfl rfl)) :); have q204 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q25 11 q19 29 rfl rfl) q203 :); have q209 := (fun (q111 : ¬Tropic.Cmp q5 q6 q7 q20) =>
     have q205 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q25 2 q20 29 rfl rfl) q111 :); have q206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q204 (Tropic.Pack.spot
     (Nat.pow 29 2)) q205 :); have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) q200 _ q206 :); (Tropic.Lin.finish q5 q25 false q7 true (Tropic.Pack.spot (Nat.pow 29 1))
     (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot
     (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))))) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 11))) (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Lin.plus _ _ _ _ _ q119 _ q207) 1 (@Tropic.checked q5 q25 _ 29 rfl rfl) q17 :) :); have q210 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q209) q17 :);
     have q213 := (fun (q42 : Tropic.Promo q5 true q20 q10) => have q211 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q42) q210 :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) q110 q211 _ (@Tropic.Mag.plus q5 q25 q6 _ (@Tropic.Mag.weak q5 q25 q6 q6 q7 _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) q20 _
     (Tropic.spot_intro q5 q25 2 q20 29 rfl rfl) (Classical.byContradiction q209) q17 (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q25 q6 q6 q20 _ (Tropic.spot_intro q5 q25 2 q20 29 rfl rfl) q10 _
     (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q42) q210 (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q25 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q212 :) :);
     have q214 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q25 8 q10 29 rfl rfl) q213 :); have q215 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q214 2 :);
     have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q40 q41) _ q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q20 _ q39) _ q216 :); have q221 := (Tropic.Op.maxComp q5 q18 (Tropic.Step.zero q5) q210 :); have q222 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q19 (Tropic.Step.zero q5)) true q221 :);
     have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 9)) q219 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q220 q222) :); have q228 := (fun
     (q225 : Tropic.Good q5 true true q20) => have q226 := (Tropic.Step.sign_zero _ q20 (Tropic.Op.maxX q5 q18 (Tropic.Step.zero q5)) q225 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q209) q17 q226 :) :); have q230 := (fun
     (q33 : ¬Tropic.Promo q5 true q20 q12) => have q218 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q25 0 q12 29 rfl rfl) q33 :); have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 0))) q218 _ q223 :); (Tropic.Lin.finish q5 q25 true q20 true (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q5 q25 2 q20 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot
     (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) 2)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Lin.plus _ _ _ _ _ q217 _ q224) 0
     (@Tropic.checked q5 q25 _ 29 rfl rfl) q228 :) :); have q231 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q230) :); have q232 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) _ _
     (Tropic.spot_intro q5 q25 2 q20 29 rfl rfl) (Classical.byContradiction q209) q17 (Tropic.Mag.rootMark q5 q6) :); have q233 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q25 2 q20 29 rfl rfl) _ _
     (Tropic.spot_intro q5 q25 0 q12 29 rfl rfl) q231 q210 (Tropic.Mag.rootMark q5 q6) :); have q235 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 0 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q25 1 q7 29 rfl rfl) q32
     (Tropic.Step.cmp_link _ q6 _ _ q231 q210) _ (Tropic.Mag.plus _ _ _ _ q232 _ q233) q234 :); (Tropic.Mag.finish _ _ q235 :)
   exact Classical.byContradiction q236)

end OAI.NumberTheory.RankCircuits.XTR.Player
