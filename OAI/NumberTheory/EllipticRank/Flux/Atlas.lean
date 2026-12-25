-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Request
public import OAI.NumberTheory.EllipticRank.XTR.Sector
public import OAI.NumberTheory.RankCircuits.NSA.StrongSat
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ShelfModel

/-- Depth-indexed browsing; each legal value covered at all sufficiently large depths. -/
def Browsable (α : Type*) {S : Space} [Law α S] : Prop :=
  ∃ f : ℕ → ℕˢ → α, (∀ n, Legal (f n)) ∧
    ∀ x : α, Legal x → ∃ N, ∀ n ≥ N, ∃ i, f n i = x

namespace Browsable

variable {α β : Type*} {S T : Space} [Law α S] [Law β T]

theorem via (h : Browsable α) (g : α → β)
    (onto : ∀ y, Legal y → ∃ x, Legal x ∧ g x = y)
    (hg : Legal g) : Browsable β := by
  obtain ⟨f,hf,u⟩ := h
  refine ⟨fun n i => g (f n i), fun n => ?_, fun y hy => ?_⟩
  · have hn : Legal (f n) := hf n
    exact fun I => plot_fun fun J r x a => Plot.app (hg J) (Plot.app (hn J) ‹Plot x›)
  obtain ⟨x,hx,rfl⟩ := onto y hy
  obtain ⟨N,hN⟩ := u x hx
  exact ⟨N,fun n hn =>
    let ⟨i,e⟩ := hN n hn
    ⟨i,congrArg g e⟩⟩

theorem prod (h : Browsable α) (k : Browsable β) : Browsable (α × β) := by
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨g,hg,v⟩ := k
  obtain ⟨a,b,e⟩ : ∃ a b : fixed ℕ ⟶ᵢ fixed ℕ, ∀ i j, ∃ t, a t = i ∧ b t = j := by
    (suffices q0 : ∃ (a : ℕ → ℕ) (b : ℕ → ℕ), ∀ (i j : ℕ), ∃ (t : ℕ), a t = i ∧ b t = j from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty Stage.first) (@Transfer.tr_std Stage.first Type ℕ)
        have q2 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q1 (@Transfer.tr_std Stage.first Type ℕ)
        have q3 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q2
        let q5 := Arr (fixed ℕ) (fixed ℕ)
        have q48 := fun (q4 : NSA.Obj.El q5) (q6 : Reidx Stage.first) (q7 : Sample → ℕ → ℕ) (q8 : Rep q6.stage q4 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
          (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage Type ℕ) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q9 (@Transfer.tr_std q6.stage Type ℕ) :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q46 := (fun (q12 : NSA.Obj.El q5) (q13 : Reidx q6.stage) (q14 : Sample → ℕ → ℕ) (q15 : Rep q13.stage q12 q14) => have q44 := (fun (q16 : NSA.Obj.El
          (fixed ℕ)) (q17 : Reidx q13.stage) (q18 : Sample → ℕ) (q19 : Rep q17.stage q16 q18) => have q42 := (fun (q20 : NSA.Obj.El (fixed ℕ)) (q21 : Reidx q17.stage) (q22 : Sample → ℕ) (q23 : Rep q21.stage q20 q22) => have q40 := (fun
          (q24 : NSA.Obj.El (fixed ℕ)) (q25 : Reidx q21.stage) (q26 : Sample → ℕ) (q27 : Rep q25.stage q24 q26) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q13) q17) q21) q25 :); have q29 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage Type ℕ) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q29 (@Transfer.tr_std q25.stage Type ℕ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q5 _ q4 _ (fun i => q7 (q13.run (q17.run (q21.run
          (q25.run i))))) q30 q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q24 _ q26 q31 q27 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q4 q24) _ q32 :);
          have q34 := (Transfer.tr_eq _ _ (ieval q4 q24) _ _ _ q33 (Rep.reidx (Rep.reidx q19 q21) q25) :); have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q17) q21) q25 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q5 _ q12 _ (fun i => q14 (q17.run (q21.run (q25.run i)))) q30 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q24 _ q26 q36 q27 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 (fixed ℕ) (fixed ℕ) q12 q24) _ q37 :); have q39 := (Transfer.tr_eq _ _ (ieval q12 q24) _ _ _ q38 (Rep.reidx q23 q25) :); (Transfer.tr_and _ _ _ _ q34 q39 :) :); (Transfer.tr_ex _ _ (fun t =>
          ieval q4 t = q16 ∧ ieval q12 t = q20) (fun i t => q7 (q13.run (q17.run (q21.run i))) t = q18 (q21.run i) ∧ q14 (q17.run (q21.run i)) t = q22 i) (@Transfer.tr_std q21.stage Type ℕ) q40 :) :); (Transfer.tr_all _ _ (fun j =>
          ∃ t, ieval q4 t = q16 ∧ ieval q12 t = j) (fun i j => ∃ t, q7 (q13.run (q17.run i)) t = q18 i ∧ q14 (q17.run i) t = j) (@Transfer.tr_std q17.stage Type ℕ) q42 :) :); (Transfer.tr_all _ _ (fun i => ∀ (j : NSA.Obj.El
          (fixed ℕ)), ∃ t, ieval q4 t = i ∧ ieval q12 t = j) (fun i i_1 => ∀ (j : ℕ), ∃ t, q7 (q13.run i) t = i_1 ∧ q14 i t = j) (@Transfer.tr_std q13.stage Type ℕ) q44 :) :);
          (@Transfer.tr_ex q6.stage q5 (fun i => ℕ → ℕ) (fun b => ∀ (i j : NSA.Obj.El (fixed ℕ)), ∃ t, ieval q4 t = i ∧ ieval b t = j) (fun i b => ∀ (i_1 j : ℕ), ∃ t, q7 i t = i_1 ∧ b t = j) q11 q46 :)
        have q49 := Transfer.tr_ex q5 _ (fun a => ∃ b, ∀ (i j : NSA.Obj.El (fixed ℕ)), ∃ t, ieval a t = i ∧ ieval b t = j) (fun (i : Sample) (a : ℕ → ℕ) => ∃ (b : ℕ → ℕ), ∀ (i j : ℕ), ∃ (t : ℕ), a t = i ∧ b t = j) q3 q48
        exact Transfer.finish _ _ q49 (fun (q50 : Sample) => q0)))
    exact ⟨fun t => t.unpair.1, fun t => t.unpair.2, fun i j => ⟨Nat.pair i j,by simp⟩⟩
  refine ⟨fun n t => (f n (a t),g n (b t)),fun n => ?_,fun x hx => ?_⟩
  · have f' : Legal (f n) := hf n
    have g' : Legal (g n) := hg n
    exact fun I =>
            plot_fun fun J r x a_1 =>
              plot_pair (Plot.app (f' J) (Plot.app (legal_ieval_const a J) ‹Plot x›))
                (Plot.app (g' J) (Plot.app (legal_ieval_const b J) ‹Plot x›))
  obtain ⟨M,hM⟩ := u x.1 (by exact fun I => plot_fst (hx I))
  obtain ⟨N,hN⟩ := v x.2 (by exact fun I => plot_snd (hx I))
  refine ⟨max M N,fun n hn => ?_⟩
  obtain ⟨i,hi⟩ := hM n ((le_max_left ..).trans hn)
  obtain ⟨j,hj⟩ := hN n ((le_max_right ..).trans hn)
  obtain ⟨t,rfl,rfl⟩ := e i j
  exact ⟨t,Prod.ext hi hj⟩

/-- Cover legal points by continuum many legal charts on a testable domain. -/
theorem chart (h : Browsable α) :
    ∃ c : (ℕ → ℕ) → ShelfGrid → α, (∀ k, Legal (c k)) ∧
      ∀ x, Legal x → ∃ k i, c k i = x := by
  obtain ⟨b,cov⟩ := shelf_cover
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨g,hg⟩ : ∃ g : fixed Letter ⟶ᵢ fixed ℕ, ∀ n, ∃ t, g t = n := by
    (suffices q0 : ∃ (g : Letter → ℕ), ∀ (n : ℕ), ∃ (t : Letter), g t = n from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Letter) _ (fun i => Letter) (@Transfer.Prog.models_empty Stage.first) (@Transfer.tr_std Stage.first Type Letter)
        have q2 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q1 (@Transfer.tr_std Stage.first Type ℕ)
        have q3 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q2
        let q5 := Arr (fixed Letter) (fixed ℕ)
        have q27 := fun (q4 : NSA.Obj.El q5) (q6 : Reidx Stage.first) (q7 : Sample → Letter → ℕ) (q8 : Rep q6.stage q4 q7) => have q25 := (fun (q9 : NSA.Obj.El (fixed ℕ)) (q10 : Reidx q6.stage) (q11 : Sample → ℕ)
          (q12 : Rep q10.stage q9 q11) => have q23 := (fun (q13 : NSA.Obj.El (fixed Letter)) (q14 : Reidx q10.stage) (q15 : Sample → Letter) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed Letter) _ (fun i => Letter) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type Letter) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q17 (@Transfer.tr_std q14.stage Type ℕ) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q5 _ q4 _ (fun i => q7 (q10.run (q14.run i))) q18 (Rep.reidx
          (Rep.reidx q8 q10) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed Letter) _ q13 _ q15 q19 q16 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed Letter)
          (fixed ℕ) q4 q13) _ q20 :); (Transfer.tr_eq _ _ (ieval q4 q13) _ _ _ q21 (Rep.reidx q12 q14) :) :); (Transfer.tr_ex _ _ (fun t => ieval q4 t = q9) (fun i t => q7 (q10.run i) t = q11 i)
          (@Transfer.tr_std q10.stage Type Letter) q23 :) :); (Transfer.tr_all _ _ (fun n => ∃ t, ieval q4 t = n) (fun i n => ∃ t, q7 i t = n) (@Transfer.tr_std q6.stage Type ℕ) q25 :)
        have q28 := @Transfer.tr_ex Stage.first q5 (fun i => Letter → ℕ) (fun g => ∀ (n : NSA.Obj.El (fixed ℕ)), ∃ t, ieval g t = n) (fun i g => ∀ (n : ℕ), ∃ t, g t = n) q3 q27
        exact Transfer.finish _ _ q28 (fun (q29 : Sample) => q0)))
    let r (n : ℕ) : Letter := ⟨0,n⟩
    have ri : Function.Injective r := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    exact ⟨_,(Function.leftInverse_invFun ri).surjective⟩
  refine ⟨fun k i => f (k 0) (g (b (fun n => k (n+1)) i)),fun k => ?_,fun x hx => ?_⟩
  · have hf' : Legal (f (k 0)) := hf _
    exact fun I =>
            plot_fun fun J r x a =>
              Plot.app (hf' J)
                (Plot.app (legal_ieval_const g J)
                  (Plot.app (legal_ieval_const (b fun n => k (n + 1)) J) ‹Plot x›))
  obtain ⟨n,hn⟩ := u x hx
  obtain ⟨j,rfl⟩ := hn n le_rfl
  obtain ⟨t,rfl⟩ := hg j
  obtain ⟨k,i,rfl⟩ := cov t
  exact ⟨(Nat.casesOn (motive := fun _ => ℕ) · n k),i,rfl⟩

set_option maxHeartbeats 4000000 in
/-- If nonpositive loss is achievable task by task, achieve it simultaneously
  within tolerance. Use legal minimizers within each chart and internal success regions;
  by `strong_sat` finitely many charts suffice. -/
theorem choose {G : Scale} (h : Browsable α) {I : NSA.Obj}
    (hi : HFinite I) (hs : hcard I ≤ tinyHorizon)
    (loss : I → α → G.R) (achieve : ∀ i, ∃ x, Legal x ∧ loss i x ≤ 0)
    {ε : G.R} (pos : 0 < ε) (hl : Legal loss) :
    ∃ f : I → α, Legal f ∧ ∀ i, loss i (f i) ≤ ε := by
  classical
  have := testable_of_tiny hi hs
  have : Nonempty ShelfGrid := by
    have g := horizonN_gt 0
    (suffices q0 : ∀ (capture : ℕ), 0 < capture → Nonempty (Fin capture × Fin capture) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q17 := fun (q1 : Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q15 := (fun (q2 : Sample → ℕ)
          (q3 : Rep q1 horizonN q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q14 := (fun (q7 : Reidx q1)
          (q8 : ∀ (i : Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin horizonN) _ (fun i => Fin (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (HFin horizonN) _ (fun i => Fin (q2 (q7.run i))) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage)
          (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q13 := (Transfer.finish _ _ (Transfer.tr_nonempty ShelfGrid _ q11) (fun (q12 : Sample) => q0 _ (q8 q12)) :);
          (Transfer.doneBase q7.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ g _ q6 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
        exact Transfer.doneClose _ _ q17); clear g; intro capture g)
    exact ⟨⟨0,g⟩,⟨0,g⟩⟩
  obtain ⟨c,hc,cov⟩ := h.chart
  have one (k) : ∃ (f : I → α) (p : IPred I), Legal f ∧
      (∀ i, i ∉ p → loss i (f i) ≤ ε) ∧
      ∀ i j, loss i (c k j) ≤ 0 → i ∉ p := by
    have hk : Legal (c k) := hc k
    obtain ⟨x,hx,h⟩ := Legal.choose_min
      (show Legal fun i j => loss i (c k j) by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (hl J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                                 (Plot.app (hk J_1) ‹Plot x_1›)) (by exact fun I_1 => plot_fun fun J r x a => legal_auto ShelfGrid J)
    obtain ⟨g,hg⟩ := Legal.approxRes
      (show Legal fun i => loss i (c k (x i)) by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (hl J) ‹Plot x_1›) (Plot.app (hk J) (Plot.app (hx J) ‹Plot x_1›)))
    refine ⟨fun i => c k (x i),ppred (fun i => ε.val/2 < g i),by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (hk J) (Plot.app (hx J) ‹Plot x_1›),?_,?_⟩
    · intro i hi
      rw [mem_ppred (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (↑ε / 2)) J) (Plot.app (legal_ieval_const g J) ‹Plot x›)))] at hi
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
       let q4 := Tropic.Step.one q3
       let q5 := Scale.R.val (loss i (c k (x i)))
       let q6 := ieval g i - q5
       have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 q6) (@Iff.refl _) (hg i)
       let q9 := Tropic.Op.sub q3 q5 (Scale.R.val ε)
       have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q11 := Scale.R.val ε / 2
       let q12 : (Tropic.Basis q3) := { base := 29, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => q9) fun h => Scale.R.val ε)) (Tropic.fork q3 5 (Tropic.fork q3 4
         (fun h => q5) fun h => ieval g i) (Tropic.fork q3 6 (fun h => q11) fun h => Tropic.Op.sub q3 (ieval g i) q11)) }
       have q13 := Tropic.spot_intro q3 q12 3 (Scale.R.val ε) 29 rfl rfl
       have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q12 2 q9 29 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q3 q12 4 q5 29 rfl rfl) (Tropic.Op.subRow q3 q5 (Scale.R.val ε))
       have q15 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) 2
       have q16 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 q6 _ (@Tropic.spot_intro q3 q12 0 q6 29 rfl rfl) q5 _ (Tropic.spot_intro q3 q12 4 q5 29 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 5 _ 29 rfl rfl)
         (@Tropic.Op.subRow q3 _ q5))) 2
       have q17 := Tropic.Op.flipMul q3 (Scale.R.val ε) (Tropic.Op.inv q3 2) q11 (Tropic.Op.divRow q3 (Scale.R.val ε) 2)
       have q18 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q3 2)
       have q19 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q3 q12 6 q11 29 rfl rfl) _ _ q13 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q17 q18)
       have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (@Tropic.Lin.rzTimes q3 q12 _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 7 _ 29 rfl rfl) q11 _ (Tropic.spot_intro q3 q12 6 q11 29 rfl rfl) _ _
         (@Tropic.spot_intro q3 q12 5 _ 29 rfl rfl) (@Tropic.Op.subRow q3 _ q11)) 2)
       have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16) _ q20
       have q32 := fun (q30 : ¬Tropic.Op.le q3 (ieval g i) q11) => Iff.mp (@Iff.refl _) hi (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 q11 _) q30)
       have q33 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (ieval g i) q11)) (Tropic.Op.leSub q3 (ieval g i) q11) (Classical.byContradiction q32)
       have q34 := Tropic.Lin.ofGood _ _ _ (Scale.R.val ε) _ _ _ (@Tropic.spot_intro q3 q12 7 _ 29 rfl rfl) q33
       have q35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) q34 2
       have q41 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Scale.R.val ε)
       have q43 := fun (q40 : Tropic.Good q3 false false (Scale.R.val ε)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val ε)) (¬Tropic.Good q3 true true (Scale.R.val ε)) q41 (Iff.mp (@RTrop.lt G 0 ε) pos)
         (Tropic.Step.of_zero q3 (Scale.R.val ε) true q40)
       let q44 := Tropic.Step.two q3
       have q54 := Tropic.Step.cmp_link q3 (Scale.v G) (Scale.R.val ε) q4 (@Scale.R.mod G ε) q43
       have q59 := fun (q57 : ¬Tropic.Good q3 true false (Scale.R.val ε)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val ε)) (¬Tropic.Good q3 true true (Scale.R.val ε)) q41 (Iff.mp (@RTrop.lt G 0 ε) pos)
         (Tropic.Step.sign_cover _ _ q57)
       have q60 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q13 (Classical.byContradiction q59)
       have q61 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q12 _ q9 _ q21) (Tropic.Pack.spot (Nat.pow 29 3)) q60
       have q64 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (@Tropic.Lin.ofGood q3 q12 _ q9 _ _ _ (@Tropic.spot_intro q3 q12 7 _ 29 rfl rfl) q33) 2
       have q76 := Tropic.checked q3 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) 29 rfl rfl
       have q78 := fun (q1 : ¬loss i (c k (x i)) ≤ ε) => have q24 := (fun (q22 : ¬Tropic.Good q3 true false q9) => have q23 := (Iff.mpr (@RTrop.le G (loss i (c k (x i))) ε) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q5 _)
         (@Tropic.Step.sign_cover q3 q9 q22)) :); (q1 q23 :) :); have q25 := (Tropic.Lin.ofGood _ _ _ (Scale.R.val ε) _ _ _ (Tropic.spot_intro q3 q12 2 q9 29 rfl rfl) (Classical.byContradiction q24) :); have q26 := (Tropic.Lin.times _ _ _ _
         (Tropic.Pack.spot (Nat.pow 29 2)) q25 2 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Scale.R.val ε) _ q21) _ q26 :); have q38 := (fun (q8 : ¬Tropic.Promo q3 false (Scale.R.val ε) q6) =>
         have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q6 29 rfl rfl) q8 :); have q29 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q28 2 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ q27 _
         (Tropic.Lin.plus _ _ _ _ _ q29 _ q35) :); (Tropic.Lin.finish q3 q12 true (Scale.R.val ε) true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q3 _ 3 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) 2)
         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) 2)) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.times
         (Tropic.Pack.spot (Nat.pow 29 0)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) 2))) q36 0 (@Tropic.checked q3 q12 _ 29 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@Iff.mp _ _
         (@RTrop.lt G _ ε) pos)) :) :); have q39 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38) :); have q50 := (fun (q46 : q5 = Scale.R.val ε) => have q47 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
         (@Tropic.Op.eqSub q3 q5 _) q46) :); have q48 := (@Iff.mpr _ (Tropic.Good q3 true true q9) (Tropic.Op.leSub q3 q5 (Scale.R.val ε)) q47 :); (q1 (Iff.mpr (@RTrop.le G (loss i (c k (x i))) ε) q48) :) :);
         have q51 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (loss i (c k (x i))) ε) (Iff.mpr (Iff.refl (¬q5 = Scale.R.val ε)) q50) :); have q53 := (fun (q45 : ¬Tropic.Cmp q3 (Scale.v G) q4 q9) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
         (q5 - Scale.R.val ε)) (@Iff.refl _) q51 (@Iff.mpr _ _ (@Iff.refl _) q45) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 1 q4 29 rfl rfl) _ _ (Tropic.spot_intro q3 q12 2 q9 29 rfl rfl)
         (Classical.byContradiction q53) q54 (Tropic.Mag.rootMark q3 (Scale.v G)) :); have q68 := (fun (q66 : Tropic.Good q3 true true q9) => have q67 := (Iff.mpr (@RTrop.le G (loss i (c k (x i))) ε) (@Iff.mpr _ _ (Tropic.Op.leSub q3 q5
         (Scale.R.val ε)) q66) :); (q1 q67 :) :); have q70 := (fun (q56 : ¬Tropic.Cmp q3 q44 q9 q6) => have q62 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q3 q12 0 q6 29 rfl rfl) q56 :);
         have q63 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q62 2 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ q61 _ (Tropic.Lin.plus _ _ _ _ _ q63 _ q64) :); (Tropic.Lin.finish q3 q12 true q9 true (Tropic.Pack.spot
         (Nat.pow 29 2)) (Tropic.spot_intro q3 q12 2 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
         (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 6)) 2) (Tropic.Pack.swap
         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 29 5)))) 2))) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) 2))) q65 1
         (@Tropic.checked q3 q12 _ 29 rfl rfl) q68 :) :); have q74 := (fun (q71 : Tropic.Good q3 false false q9) => have q72 := (@Iff.mpr _ (Tropic.Good q3 true true q9) (Tropic.Op.leSub q3 q5 (Scale.R.val ε))
         (Tropic.Step.of_zero _ _ true q71) :); (q1 (Iff.mpr (@RTrop.le G (loss i (c k (x i))) ε) q72) :) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 2 q9 29 rfl rfl) _ _ (Tropic.spot_intro q3 q12 0 q6 29 rfl rfl)
         (Classical.byContradiction q70) q74 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q6 29 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q4 29 rfl rfl) q7
         (Tropic.Step.cmp_link _ q44 _ _ q39 q43) _ (Tropic.Mag.plus _ _ _ _ q55 _ q75) q76 :); (Tropic.Mag.finish _ _ q77 :)
       exact Classical.byContradiction q78)
    intro i j le
    rw [mem_ppred (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (↑ε / 2)) J) (Plot.app (legal_ieval_const g J) ‹Plot x›)))]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Scale.R.val ε / 2
     let q4 := ieval g i
     let q5 := @Scale.R.val G 0
     let q6 := Scale.R.val (loss i (c k j)) - q5
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     have q9 := Tropic.Op.subRow q8 (Scale.R.val (loss i (c k j))) (Tropic.Step.zero q8)
     let q10 := Scale.R.val (loss i (c k (x i)))
     let q11 := Tropic.Step.one q8
     let q12 := q5 - Scale.R.val ε
     let q13 : (Tropic.Basis q8) := { base := 39, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q6) (Tropic.fork q8 1 (fun h => Tropic.Step.zero q8) fun h => Scale.R.val (loss i (c k j)))) (Tropic.fork q8 3 (fun h =>
                                        q3) (Tropic.fork q8 4 (fun h => Scale.R.val ε) fun h => Tropic.Op.sub q8 q4 q3))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q4) (Tropic.fork q8 7 (fun h => q4 - q10) fun h => q10))
       (Tropic.fork q8 9 (fun h => Tropic.Op.sub q8 q10 (Scale.R.val (loss i (c k j)))) (Tropic.fork q8 10 (fun h => q11) fun h => q12))) }
     have q14 := Tropic.spot_intro q8 q13 1 (Tropic.Step.zero q8) 39 rfl rfl
     have q15 := Tropic.spot_intro q8 q13 2 (Scale.R.val (loss i (c k j))) 39 rfl rfl
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q13 0 q6 39 rfl rfl) _ _ q14 _ _ q15 q9
     have q17 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q16)
     have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q8))
     have q19 := @Iff.mp _ (Tropic.Good q8 true true (Scale.R.val (loss i (c k j)))) (@RTrop.le G (loss i (c k j)) 0) le
     have q20 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q14 q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q15 q19)
     have q22 := Tropic.spot_intro q8 q13 4 (Scale.R.val ε) 39 rfl rfl
     have q23 := Tropic.Op.flipMul q8 (Scale.R.val ε) (Tropic.Op.inv q8 2) q3 (Tropic.Op.divRow q8 (Scale.R.val ε) 2)
     have q24 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
     have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q13 3 q3 39 rfl rfl) _ _ q22 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q23 q24)
     have q26 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 5 _ 39 rfl rfl) q3 _ (Tropic.spot_intro q8 q13 3 q3 39 rfl rfl) q4 _ (@Tropic.spot_intro q8 q13 6 q4 39 rfl rfl)
       (@Tropic.Op.subRow q8 q4 q3))) 2
     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q13 _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 9 _ 39 rfl rfl) _ _ q15 q10 _ (@Tropic.spot_intro q8 q13 8 q10 39 rfl rfl) (@Tropic.Op.subRow q8 q10 _)) 2) _
       (@Tropic.Lin.rzTimes q8 q13 _ q16 2)
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q13 _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 7 _ 39 rfl rfl) q10 _ (@Tropic.spot_intro q8 q13 8 q10 39 rfl rfl) q4 _
       (@Tropic.spot_intro q8 q13 6 q4 39 rfl rfl) (@Tropic.Op.subRow q8 q4 q10)) 2) _ q27
     have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26) _ q28
     have q30 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q8))
     have q31 := Tropic.Lin.ofGood _ _ _ (Scale.R.val ε) _ _ _ q14 q30
     have q32 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) q31 2
     have q42 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q11 (q4 - q10)) (@Iff.refl _) (hg i)
     have q44 := Tropic.Op.ltNot q8 (Tropic.Step.zero q8) (Scale.R.val ε)
     have q46 := fun (q43 : Tropic.Good q8 false false (Scale.R.val ε)) => @Iff.mp (q5 < Scale.R.val ε) (¬Tropic.Good q8 true true (Scale.R.val ε)) q44 (Iff.mp (@RTrop.lt G 0 ε) pos) (Tropic.Step.of_zero q8 (Scale.R.val ε) true q43)
     let q47 := Tropic.Step.two q8
     have q53 := fun (q50 : q5 = Scale.R.val ε) => have q51 := (Tropic.Step.of_zero q8 (Scale.R.val ε) true (@Iff.mp _ _ (@Tropic.Op.eqZero q8 _) q50) :);
       (@Iff.mp (q5 < Scale.R.val ε) (¬Tropic.Good q8 true true (Scale.R.val ε)) q44 (Iff.mp (@RTrop.lt G 0 ε) pos) q51 :)
     have q54 := Tropic.Op.impApp _ _ (@Scale.R.gap G 0 ε) (Iff.mpr (Iff.refl (¬q5 = Scale.R.val ε)) q53)
     have q56 := fun (q49 : ¬Tropic.Cmp q8 (Scale.v G) q11 q12) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q12) (Iff.refl (¬Scale.Tiny G q12)) q54 (@Iff.mpr _ _ (@Iff.refl _) q49)
     have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 10 q11 39 rfl rfl) _ _ (Tropic.spot_intro q8 q13 11 q12 39 rfl rfl) (Classical.byContradiction q56) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.rootMark q8 (Scale.v G))
     have q60 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 q12 _ (Tropic.spot_intro q8 q13 11 q12 39 rfl rfl) _ _ q22 _ _ q14 (@Tropic.Op.subRow q8 _ _)))
     have q62 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) (Tropic.Step.cmp_z _ _ _ _ q42)
     have q64 := fun (q59 : ¬Tropic.Cmp q8 q47 q12 (Scale.R.val ε)) => have q61 := (Tropic.Lin.plus q8 q13 false q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Lin.ofGood _ _ false q12 true _ _ q14 rfl) (Tropic.Pack.spot
       (Nat.pow 39 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q22 q59) :); (Tropic.Lin.finish q8 q13 false q12 true (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.spot_intro q8 q13 11 q12 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 39 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.spot (Nat.pow 39 4))))
                                                                                 (Tropic.Lin.plus _ _ _ _ _ q60 _ q61) 0 (@Tropic.checked q8 q13 _ 39 rfl rfl) q62 :)
     have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 11 q12 39 rfl rfl) _ _ q22 (Classical.byContradiction q64) q62 (Tropic.Mag.twoMark q8 (Scale.v G))
     have q68 := fun (q41 : Tropic.Promo q8 true (Scale.R.val ε) (q4 - q10)) => have q48 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) q46 :); have q58 := (Tropic.Mag.weak _ _ _ q47 _ _ q22 _ _
       (Tropic.spot_intro q8 q13 7 (q4 - q10) 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) q46 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q66 := (Tropic.Mag.plus _ _ _ _ q57 _ (Tropic.Mag.plus _ _ _ _ q58 _ q65) :);
       have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q13 7 (q4 - q10) 39 rfl rfl) _ _ (Tropic.spot_intro q8 q13 10 q11 39 rfl rfl) q42 q48 _ q66 (@Tropic.checked q8 q13 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :)
     have q69 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 7 (q4 - q10) 39 rfl rfl) q68
     have q70 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q69 2
     have q71 := Tropic.Op.leSub q8 q10 (Scale.R.val (loss i (c k j)))
     have q72 := @RTrop.le G (loss i (c k (x i))) (loss i (c k j))
     have q73 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q10 (Scale.R.val (loss i (c k j))))) q71 (Iff.mp q72 (h i j))
     have q74 := Tropic.Lin.ofGood _ _ _ (Scale.R.val ε) _ _ _ (@Tropic.spot_intro q8 q13 9 _ 39 rfl rfl) q73
     have q75 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) q74 2
     have q83 := fun (q1 : ¬¬q3 < q4) => have q35 := (fun (q34 : ¬q3 < q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q37 := (fun (q33 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q4 q3)) => Iff.mp (Tropic.Op.ltNot q8 q3 q4)
       (Classical.byContradiction q35) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 q3) (@Tropic.Step.sign_cover q8 _ q33)) :); have q38 := (Tropic.Lin.ofGood _ _ _ (Scale.R.val ε) _ _ _ (@Tropic.spot_intro q8 q13 5 _ 39 rfl rfl)
       (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 5)) q38 2 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Scale.R.val ε) _ q29) _
       (Tropic.Lin.plus _ _ _ _ _ q32 _ q39) :); have q80 := (fun (q21 : ¬Tropic.Promo q8 true (Scale.R.val ε) q6) => have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 0 q6 39 rfl rfl) q21 :);
       have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) q76 2 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ q70 _ (Tropic.Lin.plus _ _ _ _ _ q75 _ q77) :); (Tropic.Lin.finish q8 q13 true
       (Scale.R.val ε) true (Tropic.Pack.spot (Nat.pow 39 4)) q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 3)) 2) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 4)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 6))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 6)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) 2)
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) 2) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q78) 0 (@Tropic.checked q8 q13 _ 39 rfl rfl)
       (@Iff.mp _ _ q44 (Iff.mp (@RTrop.lt G 0 ε) pos)) :) :); have q81 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q80) :);
       (Tropic.Lin.finish q8 q13 true q6 true (Tropic.Pack.spot (Nat.pow 39 0)) (@Tropic.spot_intro _ _ 0 _ 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0))
          (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))
          (Tropic.Lin.plus _ _ _ _ _ q17 _ q20) 0 (@Tropic.checked q8 q13 _ 39 rfl rfl) q81 :)
     exact Classical.byContradiction q83)
  choose f p hf hit keep using one
  have patch (a : Finset (ℕ → ℕ)) :
      ∃ g : I → α, Legal g ∧ ∀ i k, k ∈ a → i ∉ p k → loss i (g i) ≤ ε := by
    induction a using Finset.induction_on with
    | empty => exact ⟨f id,hf id,by simp⟩
    | insert k _ _ ih =>
      obtain ⟨g,hg,h⟩ := ih
      have hk : Legal (f k) := hf k
      refine ⟨fun i => if i ∈ p k then g i else f k i,by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const (p k) J) ‹Plot x›)) (Plot.app (hg J) ‹Plot x›) (Plot.app (hk J) ‹Plot x›),?_⟩
      intro i j hj hij
      dsimp only
      split
      · rcases Finset.mem_insert.mp hj with rfl|hj
        · contradiction
        exact h i j hj hij
      · exact hit k i ‹_›
  by_contra! bad
  obtain ⟨i,fail⟩ := strong_sat hi hs p (fun a => by
    obtain ⟨g,hg,h⟩ := patch a
    obtain ⟨i,hi⟩ := bad g hg
    exact ⟨i,fun k hk => by_contradiction fun z => hi.not_ge (h i k hk z)⟩)
  obtain ⟨x,hx,w⟩ := achieve i
  obtain ⟨k,j,rfl⟩ := cov x hx
  exact keep k i j w (fail k)

end Browsable

variable {m : Mill z}

/-- Mill enumeration clamped to cuts. -/
def browseSub (n : ℕ) (X : m.C.Obj) (j : ℕˢ) := X.hull (m.browse n X.wire j)

theorem legal_browseSub (n : ℕ) : Legal (@browseSub z m n) := by unfold browseSub; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Obj.legal_hull J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                   (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (m.legal_browse n J_1) (Plot.app (Obj.legal_wire J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›)

theorem browseSub_all {P : Probe} {A : P → m.C.Obj} (ha : Legal A)
    {U : ∀ i, (A i).Sub} (hu : Legal U) :
    ∃ N, ∀ n ≥ N, ∃ j : P ⟶ᵢ fixed ℕ, ∀ i, browseSub n (A i) (j i) = U i := by
  obtain ⟨N,hN⟩ := m.enum_all (P := P) (a := fun i => (A i).wire) (by exact fun I => plot_fun fun J r x a => Plot.app (Obj.legal_wire J) (Plot.app (ha J) ‹Plot x›))
    (U := fun i => (U i).zone) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Obj.Sub.legal_zone J) (Plot.app (ha J) ‹Plot x›)) (Plot.app (hu J) ‹Plot x›))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨j,hj⟩ := hN n hn
  refine ⟨j,fun i => ?_⟩
  rw [browseSub,hj]
  apply HX.Obj.Sub.zone_injective
  change _ ⊓ _ ⊔ _ = _
  rw [inf_eq_left.mpr (U i).hi, sup_eq_left.mpr (U i).lo]

namespace Browsable
variable (X : m.C.Obj)

theorem cuts (I : NSA.Obj.{0}) [Testable I] : Browsable (I → X.Sub) := by
  obtain ⟨P,r,s,w⟩ := Testable.exists_retract (A := I)
  obtain ⟨a,e⟩ : ∃ a : fixed ℕ ⟶ᵢ I ⟶ᵢ fixed ℕ, ∀ y, ∃ x, a x = y := by
    have h : HFinite I := Testable.finite
    (suffices q0 : ∀ (I : Type), Finite I → ∃ (a : ℕ → I → ℕ), ∀ (y : I → ℕ), ∃ (x : ℕ), a x = y from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q12 := Arr I (fixed ℕ)
        let q16 := Arr (fixed ℕ) q12
        have q52 := fun (q1 : Stage) => have q50 := (fun (q2 : Sample → Type) (q3 : Rep q1 I q2) => have q5 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2
          (@Transfer.Prog.models_empty q1) q3)) :); have q49 := (fun (q6 : Reidx q1) (q7 : ∀ (i : Sample), Finite (q2 (q6.run i))) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ)
          (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage Type ℕ) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q9 (@Transfer.tr_std q6.stage Type ℕ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 (q6.run i) → ℕ) q8 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q45 := (fun (q15 : NSA.Obj.El q16)
          (q17 : Reidx q6.stage) (q18 : (i : Sample) → ℕ → q2 (q6.run (q17.run i)) → ℕ) (q19 : Rep q17.stage q15 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q17.run i)))
          (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q6) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q20 (@Transfer.tr_std q17.stage Type ℕ) :);
          have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q43 := (fun (q23 : NSA.Obj.El q12) (q24 : Reidx q17.stage) (q25 : (i : Sample) → q2 (q6.run (q17.run (q24.run i))) → ℕ)
          (q26 : Rep q24.stage q23 q25) => have q41 := (fun (q27 : NSA.Obj.El (fixed ℕ)) (q28 : Reidx q24.stage) (q29 : Sample → ℕ) (q30 : Rep q28.stage q27 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _
          (fun i => ℕ) (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage Type ℕ) :); have q32 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q17) q24) q28 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ I _ (fun i => q2 (q6.run (q17.run (q24.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q33
          (@Transfer.tr_std q28.stage Type ℕ) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 (q6.run (q17.run (q24.run
          (q28.run i)))) → ℕ) q31 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ q15 _ (fun i => q18 (q24.run (q28.run i))) q36 (@Rep.reidx _ q16 _ q15 _ (@Rep.reidx _ q16 _ q15 q18 q19 q24) q28) :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q27 _ q29 q37 q30 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q12 q15 q27) _ q38 :); (Transfer.tr_eq _ _
          (ieval q15 q27) _ _ _ q39 (@Rep.reidx _ q12 _ q23 q25 q26 q28) :) :); (Transfer.tr_ex _ _ (fun x => ieval q15 x = q23) (fun i x => q18 (q24.run i) x = q25 i) (@Transfer.tr_std q24.stage Type ℕ) q41 :) :);
          (@Transfer.tr_all q17.stage q12 (fun i => q2 (q6.run (q17.run i)) → ℕ) (fun y => ∃ x, ieval q15 x = y) (fun i y => ∃ x, q18 i x = y) q22 q43 :) :); have q46 := (@Transfer.tr_ex q6.stage q16 (fun i => ℕ → q2 (q6.run i) → ℕ)
          (fun a => ∀ (y : NSA.Obj.El q12), ∃ x, ieval a x = y) (fun i a => ∀ (y : q2 (q6.run i) → ℕ), ∃ x, a x = y) q14 q45 :); have q48 := (Transfer.finish _ _ q46 (fun (q47 : Sample) => q0 _ (q7 q47)) :);
          (Transfer.doneBase q6.stage _ q48 :) :); (Transfer.dischargeProof _ _ _ h _ q5 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
        exact Transfer.doneClose _ _ q52); rename_i qc0; clear I qc0 r s w h; intro I h)
    exact exists_surjective_nat _
  refine ⟨fun n j i => browseSub n X (a j i), fun n => by exact fun I_1 => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (legal_browseSub n J_1) (legal_auto X J_1)) (Plot.app (Plot.app (Plot.app (Plot.app
                                                            (legal_ieval J_1) (legal_auto I J_1)) (legal_auto (fixed ℕ) J_1)) (Plot.app (legal_ieval_const a J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                            (plot_id J_1))))) ‹Plot x_1›), fun y hy => ?_⟩
  obtain ⟨N,hN⟩ := browseSub_all (P := P) (A := fun _ => X) (by exact fun I => plot_fun fun J r x a => legal_auto X J)
    (U := fun i => y (r i)) (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (hy J) (Plot.app (legal_ieval_const r J) ‹Plot x›))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨j,hj⟩ := hN n hn
  obtain ⟨j',ej⟩ := Legal.internal (show Legal (fun i => j (s i)) by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_ieval_const j J) (Plot.app (legal_ieval_const s J) ‹Plot x›))
  obtain ⟨x,rfl⟩ := e j'
  refine ⟨x,?_⟩
  funext i
  dsimp only
  rw [← congrFun ej i,hj,w]

theorem cut : Browsable X.Sub :=
  let i : fixed Unit := std ()
  (cuts X (fixed Unit)).via (hg := by exact fun I => plot_fun fun J r x a => Plot.app ‹Plot x› (legal_auto i J)) (fun f => f i) (fun y _ => ⟨fun _ => y,by exact fun I => plot_fun fun J r x a => legal_auto y J,rfl⟩)

theorem sector : Browsable X.Sector :=
  ((cut X).prod (cut X)).via (hg := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Obj.Sector.legal_mk J) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_inf J) (legal_auto X J))
                                         (plot_fst ‹Plot x›)) (plot_snd ‹Plot x›))) (plot_snd ‹Plot x›)) (plot_proof fun i => inf_le_right))
    (fun z => ⟨z.1 ⊓ z.2,z.2,inf_le_right⟩)
    (fun x _ => ⟨(x.lo,x.hi),by exact fun I => legal_auto (x.lo, x.hi) I,HX.Obj.Sector.ext (inf_eq_left.mpr x.le) rfl⟩)
