-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Execute
public import OAI.NumberTheory.EllipticRank.XTR.DAG.MergeBill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {I : NSA.Obj.{0}} [Testable I]

theorem accum {d len : ℕˢ} (h : V.IDC d) (ld : len ≤ d) (ml : G.Mod len)
    {m N : ℤˢ} (cap : FitsZ G N) (mx : FitsZ G m)
    (n : ℕˢ → ℤˢ) (ln : Legal n) (size : ∀ t, 0 ≤ n t ∧ n t ≤ N)
    (n0 : n 0 = 0) (ns : ∀ t < len, n (t+1) = m + n t)
    {x : ℕˢ → I → ℤˢ → V.Sector} (lx : Legal x)
    (rx : ∀ t i, v.Ready m (x t i)) (cx : ∀ t i, v.clean (x t i)) :
    ∃ y : ℕˢ → I → ℤˢ → V.Sector, Legal y ∧ (∀ t i, v.Ready (n t) (y t i)) ∧
      (∀ t ≤ len, ∀ i, v.clean (y t i)) ∧ (∀ i, y 0 i = v.nil) ∧
      ∀ t < len, ∀ i, y (t+1) i = v.merge mx (x t i) (y t i) := by
  have := (mx.mono v.fine).seg
  obtain ⟨y,ly,ry,y0,s⟩ := v.execute cap h ld n ln size (x := fun _ : I => v.nil) (by exact fun I_1 => plot_fun fun J r x a => legal_nil v J)
    (fun _ => n0.symm ▸ v.ready_nil) (fun t i z => v.merge mx (x t i) (z i))
    (by
      unfold merge weave
      apply Braid.join
      exact .inf (.const (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (lx J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                               (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (I ×ᵢ ZSeg 0 N)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                               (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                               (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ ×ᵢ I ×ᵢ ZSeg 0 N)) (ZSeg 0 m)) J) ‹Plot x_1›))))) (Transfer.Prog.plot_read
                               ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
                               (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 N)) J)
                               (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                               (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ))
                               (I ×ᵢ ZSeg 0 N)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                               (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                               (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ ×ᵢ I ×ᵢ ZSeg 0 N)) (ZSeg 0 m)) J) ‹Plot x_1›))))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => min ρ.1.2 ρ.2)
        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2))
        (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) m) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
        (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ ×ᵢ I ×ᵢ ZSeg 0 N))
          (ZSeg 0 m)) J) ‹Plot x_1›))))) (legal_auto m J))))) (v.fetch_braid cap (by exact fun I_1 => plot_fun fun J r x a => Plot.app (ln J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (I ×ᵢ ZSeg 0 N)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ ×ᵢ I ×ᵢ ZSeg 0 N)) (ZSeg 0 m)) J) ‹Plot x›))))) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 N)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (I ×ᵢ ZSeg 0 N)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ ×ᵢ I ×ᵢ ZSeg 0 N)) (ZSeg 0 m)) J) ‹Plot x›)))))) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
        ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push
          ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
          (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 N)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
          (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (I ×ᵢ ZSeg 0 N)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ ×ᵢ I ×ᵢ ZSeg 0 N))
          (ZSeg 0 m)) J) ‹Plot x›))))))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) m) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ ×ᵢ I ×ᵢ ZSeg 0 N)) (ZSeg 0 m)) J) ‹Plot x›))))) (legal_auto m J)))))))
    (by
      intro t k i z r
      rw [ns t k]
      exact ready_merge mx (rx t i) (r i))
  refine ⟨y,ly,ry,fun t tl i => ?_,congrFun y0,s⟩
  have tc : 0 ≤ (t : ℝˢ) ∧ (t : ℝˢ) ≤ len := by (suffices q0 : ∀ (x40 : ℕ), ∀ {x41 : ℕ}, (x40 ≤ x41) → @And (@LE.le ℝ _ 0 (Nat.cast x40)) (@LE.le ℝ _ (Nat.cast x40) (Nat.cast x41)) from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                                      (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 len q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                      (fixed ℕ) _ len _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q23 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2
                                                      (q9.run i) ≤ q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q9.stage)
                                                      (@Transfer.tr_std q9.stage ℝ 0) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                                      (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast t) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                      (hnatCast t) _ (fun i => Nat.cast (q2 (q9.run i))) q11 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _
                                                      (fun ρ => ℝ) (fixed ℝ) _ (hnatCast t) _ (fun i => Nat.cast (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                      (fixed ℕ) _ len _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (@hnatCast._proof_1 ℝ Real.instNatCast len) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast len) _ (fun i => Nat.cast (q4 (q9.run i))) q16 q18 :);
                                                      have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q15 q20) (fun (q21 : ShelfModel.Sample) => q0 _
                                                      (q10 q21)) :); (Transfer.doneBase q9.stage _ q22 :) :); (Transfer.dischargeProof _ _ _ tl _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                                    exact Transfer.doneClose _ _ q28); clear len ld ml ns s t tl; intro t len tl); simp [tl]
  have e := descendNat (lf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_bill v J) (legal_auto N J)) (plot_proof fun i => cap)) (Plot.app (Plot.app (ly J) ‹Plot x›) (legal_auto i J))) (Plot.app
    (ln J) ‹Plot x›)) v.fine (
                               show G.Mod t by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 : (Hy ℝ) := hnatCast t
                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                let q6 := Tropic.Step.one q5
                                                have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast len) fun h => Tropic.Op.sub q5 q2
                                                  (hnatCast len)) }) 2 (hnatCast len) 7 rfl rfl
                                                have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast len) fun h => Tropic.Op.sub q5 q2
                                                  (hnatCast len)) }) 3 (Tropic.Op.sub q5 q2 (hnatCast len)) 7 rfl rfl
                                                have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast len))) (Tropic.Op.leSub q5 q2 (hnatCast len)) (And.right tc)
                                                have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast len) fun h => Tropic.Op.sub q5 q2
                                                  (hnatCast len)) }) 0 q6 7 rfl rfl
                                                have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast len) fun h => Tropic.Op.sub q5 q2
                                                  (hnatCast len)) }) 1 q2 7 rfl rfl
                                                have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast len) fun h => Tropic.Op.sub q5 q2
                                                  (hnatCast len)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 1)))))) 7 rfl rfl
                                                have q27 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast t) q15 :); (Tropic.Step.cmp_z q5
                                                  (Scale.v G) q2 q6 q1 q16 :) :); have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast len)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :);
                                                  have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _
                                                  (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q13 :); (Tropic.Lin.finish q5
                                                  ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast len) fun h => Tropic.Op.sub q5 q2 (hnatCast len)) }) true q2 true
                                                  (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
                                                  (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 3))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q5
                                                  (Scale.v G) q2 q6 q1) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q21 ml q20 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _
                                                  (@Tropic.Mag.weak q5 _ _ _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q10 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                                  have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q24 q1 q8 _ q23 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                exact Classical.byContradiction q27))
    (fun a => v.bill cap (y a i) (n a)) (by
      intro a at'
      have k := at'.trans_le tl
      rw [s a k, ns a k]
      have u := bill_merge cap mx (rx a i) (ry a i) (size a).1
        (by rw [←ns a k]; exact (size _).2)
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := bill v cap (merge v mx (x a i) (y a i)) (m + n a)
       let q3 := bill v cap (y a i) (n a)
       have q7 := fun (q4 : Probe) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) a q4 :); (Plot.app (Plot.app (lx q4) q5) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q4) :)
       have q8 := @Scale.instIsStrictOrderedRingR H
       let q9 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
       let q10 := Tropic.Step.one q9
       let q11 := max (bill v cap (x a i) m - 0) 0
       have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.res H (Scale.v G)) q10 q11) (@Iff.refl _) (clean.bill (cx a i) cap q7 m)
       let q14 := q2 - q3
       let q15 := max q14 0
       let q16 := Tropic.Op.sub q9 q15 (Tropic.Step.zero q9)
       let q17 : (Tropic.Basis q9) := { base := 31, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q10) (Tropic.fork q9 2 (fun h => q15) fun h => q16)) (Tropic.fork q9 5
                                          (Tropic.fork q9 4 (fun h => q14) fun h => q3) (Tropic.fork q9 6 (fun h => q2) fun h => Tropic.Op.sub q9 q15 q14))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h =>
         Tropic.Step.zero q9) fun h => bill v cap (x a i) m) (Tropic.fork q9 10 (fun h => bill v cap (x a i) m + q3) fun h => q2 - (bill v cap (x a i) m + q3))) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => Tropic.Op.sub q9 (max
         (q2 - (bill v cap (x a i) m + q3)) 0) (q2 - (bill v cap (x a i) m + q3))) fun h => max (q2 - (bill v cap (x a i) m + q3)) 0) (Tropic.fork q9 14 (fun h => bill v cap (x a i) m - 0) fun h => Tropic.Op.sub q9 q11 (bill v cap
         (x a i) m - 0)))) }
       have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 4 q14 31 rfl rfl) _ _ (Tropic.spot_intro q9 q17 5 q3 31 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q2 31 rfl rfl) (Tropic.Op.subRow q9 q2 q3)
       have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 q17 7 _ 31 rfl rfl) _ _ (Tropic.spot_intro q9 q17 4 q14 31 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q15 31 rfl rfl) (Tropic.Op.subRow q9 q15 q14)
       have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q16 _ (@Tropic.spot_intro q9 q17 3 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 8 _ 31 rfl rfl) q15 _
         (Tropic.spot_intro q9 q17 2 q15 31 rfl rfl) (@Tropic.Op.subRow q9 q15 _))) _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 9 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q9 q17 5 q3 31 rfl rfl) _ _
         (@Tropic.spot_intro q9 q17 10 _ 31 rfl rfl) rfl)
       have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 10 _ 31 rfl rfl) q2 _ (Tropic.spot_intro q9 q17 6 q2 31 rfl rfl)
         (@Tropic.Op.subRow q9 q2 _)) _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 12 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 13 _ 31 rfl rfl)
         (@Tropic.Op.subRow q9 _ _)))
       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 8 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 9 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ _)) _
         (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 14 _ 31 rfl rfl) q11 _ (@Tropic.spot_intro q9 q17 0 q11 31 rfl rfl) (@Tropic.Op.subRow q9 q11 _)))
       have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
       let q27 := Tropic.Step.two q9
       have q28 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q16 _ (@Tropic.spot_intro q9 q17 3 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 8 _ 31 rfl rfl) q15 _
         (Tropic.spot_intro q9 q17 2 q15 31 rfl rfl) (@Tropic.Op.subRow q9 q15 _)))
       have q29 := Tropic.spot_intro q9 q17 8 (Tropic.Step.zero q9) 31 rfl rfl
       have q30 := Tropic.Lin.ofGood _ _ false q15 false _ _ q29 rfl
       have q52 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q9 q17 15 _ 31 rfl rfl) (@Tropic.Op.maxX q9 _ _)
       have q54 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q9 q17 12 _ 31 rfl rfl) (@Tropic.Op.maxX q9 _ _)
       have q65 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
       have q67 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q2 q3) => have q34 := (fun (q33 : ¬Tropic.Cmp q9 (Scale.res H (Scale.v G)) q10 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q12) :); have q37 := (fun (q26 : ¬Tropic.Cmp q9 q27 q15 q16) => have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 3 q16 31 rfl rfl) q26 :);
         have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) q30 (Tropic.Pack.spot (Nat.pow 31 3)) q31 :); (Tropic.Lin.finish q9 q17 false q15 false (Tropic.Pack.spot (Nat.pow 31 2))
         (Tropic.spot_intro q9 q17 2 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0 (@Tropic.checked q9 q17 _ 31 rfl rfl) q35 :) :); have q40 := (fun
         (q25 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q15 q14)) => have q38 := (Tropic.Op.maxComp q9 q14 (Tropic.Step.zero q9) q25 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q38 :) :);
         have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q9 q17 7 _ 31 rfl rfl) q41 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q9 q17 1 q10 31 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q15 31 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rootMark q9 (Scale.res H (Scale.v G))) :); have q47 := (fun
         (q43 : Tropic.Promo q9 true q16 (max (q2 - (bill v cap (x a i) m + q3)) 0)) => have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q9 q17 _ _ (@Tropic.Mag.weak q9 q17 _ q27 q15 _
         (Tropic.spot_intro q9 q17 2 q15 31 rfl rfl) q16 _ (Tropic.spot_intro q9 q17 3 q16 31 rfl rfl) (Classical.byContradiction q37) q35 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q17 _ q27 q16 _
         (Tropic.spot_intro q9 q17 3 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 13 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q9 q16 _ _ q43) (@Tropic.Step.cmp_link q9 q27 q15 q16 (Classical.byContradiction q37) q35)
         (@Tropic.Mag.twoMark q9 _))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q17 13 _ 31 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q10 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) u)
         (@Tropic.Step.cmp_link q9 q27 q16 _ (@Tropic.Step.promo_cmp q9 q16 _ _ q43) (@Tropic.Step.cmp_link q9 q27 q15 q16 (Classical.byContradiction q37) q35)) _ q45 (@Tropic.checked q9 q17 _ 31 rfl rfl) :);
         (Tropic.Mag.finish _ _ q46 :) :); have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q17 13 _ 31 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q42
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q24) _ q49 :); have q59 := (fun (q56 : Tropic.Good q9 true true q16) =>
         have q57 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q9 q14 (Tropic.Step.zero q9)) q56 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q57 :) :); have q61 := (fun (q13 : ¬Tropic.Promo q9 true q16 q11) =>
         have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q11 31 rfl rfl) q13 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q51 (Tropic.Pack.spot
         (Nat.pow 31 15)) q52 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q54 _ q53 :); (Tropic.Lin.finish q9 q17 true q16 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q9 _ 3 q16 31 rfl rfl)
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11))
         (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 31 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))))) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 31 0))) (Tropic.Pack.spot (Nat.pow 31 15))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q55) 0 (@Tropic.checked q9 q17 _ 31 rfl rfl) q59 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61) :);
         have q63 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 :); have q64 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q9 q17 _ _ (@Tropic.Mag.weak q9 q17 _ q27 q15 _
         (Tropic.spot_intro q9 q17 2 q15 31 rfl rfl) q16 _ (Tropic.spot_intro q9 q17 3 q16 31 rfl rfl) (Classical.byContradiction q37) q35 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q17 _ q27 q16 _
         (Tropic.spot_intro q9 q17 3 q16 31 rfl rfl) q11 _ (Tropic.spot_intro q9 q17 0 q11 31 rfl rfl) q62 q63 (@Tropic.Mag.twoMark q9 _))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q11 31 rfl rfl) _ _
         (Tropic.spot_intro q9 q17 1 q10 31 rfl rfl) q12 (Tropic.Step.cmp_link _ q27 _ _ q62 q63) _ q64 q65 :); (Tropic.Mag.finish _ _ q66 :)
       exact Classical.byContradiction q67))
  rw [n0,v.bill_zero cap (by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto 0 I_1)) (legal_auto i I_1))] at e
  exact (ry t i).clean_of cap (size t).2 e

end OAI.NumberTheory.RankCircuits.XTR.Vertical
