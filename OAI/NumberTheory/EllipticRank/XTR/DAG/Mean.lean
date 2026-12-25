-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Safe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open Coins Tally Classical

/-- A liftable AE bound via legal null indicators. -/
private theorem ae {S : NSA.Obj} [Testable S] [Nonempty S] [HFinite S]
    {f r : S → G.R} (lf : Legal f) (lr : Legal r) (e : ravg r = 0)
    (p : ∀ s, 0 ≤ r s) {c : G.R} (h : ∀ s, r s < 1 → f s ≤ c) :
    ravg f ≤ c := by
  obtain ⟨s,k⟩ := lf.exists_max
  let m := max (f s - c) 0
  have m0 : 0 ≤ m := le_max_right ..
  have t : ravg f ≤ c + m * ravg r := by
    (suffices q0 : ∀ (i : NSA.Obj.El S), f i ≤ c + m * r i from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3
        have q4 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El S) (q3 : Plot q2) => Plot.app (lf q1) q3
        have q5 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q4
        let q6 := HDist.measure (HDist.unif S)
        have q7 := @HMeasure.slim_of_testable _ q6 qi1
        have q8 := @instModMassMeasure S G (HDist.unif S)
        have q9 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval q6) (fun i => f i) q5
        have q10 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q7) c rfl
        have q14 := fun (q11 : Probe) (q12 : NSA.Obj.El q11.obj → NSA.Obj.El S) (q13 : Plot q12) => Plot.app (lr q11) q13
        have q15 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => r i) q14
        have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval q6) (fun i => r i) q15
        have q17 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q7 q8 _ (@instSupportSupp S q6)
        have q18 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q9 (Sums.add _ q10 (Sums.mul_left _ m q16)) True.intro q0))
    intro j
    rcases lt_or_ge (r j) 1 with g|g
    · exact (h j g).trans (le_add_of_nonneg_right (mul_nonneg m0 (p _)))
    · exact (k j).trans (sub_le_iff_le_add'.mp ((le_max_left ..).trans
        (le_mul_of_one_le_right m0 g)))
  simpa [e] using t

variable {m o : ℤˢ} {n : ℕˢ} {I : NSA.Obj.{0}} [Testable I] [Testable (Coins n)]
variable {a b : ℕˢ → I → I}

include v

/-- Midpoint execution, with one seed string per run. The estimate is
averaged over strings and pointwise in nodes. -/
theorem ensemble (idc : V.IDC iterCap) (nc : n ≤ iterCap) (mn : G.Mod n)
    (mx : FitsZ G m) (mo : G.Mod o)
    (la : Legal a) (lb : Legal b) {X : I → O.Flag} (lx : Legal X)
    (bx : ∀ i, (X i).ZOn o (o+m)) :
    ∃ Y : ℕˢ → I → Coins n → O.Flag, Legal Y ∧
      (∀ t i s, (Y t i s).ZOn o (o+m)) ∧
      (∀ i s, Y 0 i s = X i) ∧
      ∀ t < n, ∀ i, ravg (fun s =>
        (Y (t+1) i s).d ((Y t (a t i) s).mid (Y t (b t i) s))) ≤ O.dim.sqrt := by
  obtain ⟨x,l,rx⟩ := v.encode mx lx bx
  obtain ⟨y,h⟩ := v.trail mx idc nc la lb l (fun i => (rx i).ready)
  obtain ⟨ok,lo,p,c⟩ := safe mn h (fun i => (rx i).clean)
  have ly : Legal y := h.leg
  let z t i s := if ok t i s then y (min t n) i s else x i
  have lz : Legal z := by exact fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => plot_fun fun J_2 r_1 x_3 a => plot_ite (Plot.app (Plot.app (Plot.app (lo J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                            (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_3›) (Plot.app (Plot.app
                            (Plot.app (ly J_2) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                            (plot_id J_2))))) (legal_auto n J_2)))) (Plot.app (Plot.asLegal ‹Plot x_2› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_3›) (Plot.app (l J_2) (Plot.app (Plot.asLegal ‹Plot x_2› J_2)
    (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
  have rz t i s : v.Ready m (z t i s) := by
    unfold z; split; exact h.ready ..; exact (rx i).ready
  have cz t i s : v.clean (z t i s) := by
    unfold z; split
    · exact c _ _ _ ‹_›
    · exact (rx i).clean
  let Y t i s := (rz t i s).decode (cz t i s) mx o mo
  have lY : Legal Y := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Ready.legal_decode J_2) (legal_auto m J_2))
                            (Plot.app (Plot.app (Plot.app (lz J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                            (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (plot_proof fun i => rz (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof fun i => cz (x (ieval r (ieval r_1 i))) (x_1
                            (ieval r_1 i)) (x_2 i))) (plot_proof fun i => mx)) (legal_auto o J_2)) (plot_proof fun i => mo)
  have read t i s : v.Reads (z t i s) m o (Y t i s) := (rz ..).reads _ _ _ _
  have rd t (k : t ≤ n) i s (g : ok t i s) : v.Reads (y t i s) m o (Y t i s) := by
    simpa only [z,min_eq_left k,if_pos g] using read t i s
  refine ⟨Y,lY,fun _ _ _ => (read ..).box,fun i s => ?_,fun t k i => ?_⟩
  · have ze : z 0 i s = x i := by simp [z,h.zero]
    exact (read ..).unique (ze.symm ▸ rx i)
  · let bad t i s : G.R := if ok t i s then 0 else 1
    have lb' : Legal bad := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_ite (Plot.app (Plot.app (Plot.app (lo J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                 (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›) (legal_auto 0 J_2)
                                 (legal_auto 1 J_2)
    have bp t i s : 0 ≤ bad t i s := by unfold bad; split; rfl; norm_num
    refine ae (r := fun s => bad t (a t i) s + bad t (b t i) s + bad (t+1) i s)
      (by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto O J)) (Plot.app (Plot.app (Plot.app (lY J) (legal_auto (t + 1) J)) (legal_auto i J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app
        (Flag.legal_mid J) (legal_auto O J)) (Plot.app (Plot.app (Plot.app (lY J) (legal_auto t J)) (legal_auto (a t i) J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (lY J) (legal_auto t J)) (legal_auto (b t i) J)) ‹Plot x›)))
        (by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Plot.app (lb' J) (legal_auto t J)) (legal_auto (a t i) J)) ‹Plot x›)) (Plot.app
              (Plot.app (Plot.app (lb' J) (legal_auto t J)) (legal_auto (b t i) J)) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (lb' J) (legal_auto (t + 1) J)) (legal_auto i J)) ‹Plot x›)) ?_ (fun s => add_nonneg (add_nonneg (bp ..) (bp ..))
        (bp ..))
      (fun s g => ?_)
    · rw [ravg_add (by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Plot.app (lb' J) (legal_auto t J)) (legal_auto (a t i) J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (lb' J)
        (legal_auto t J)) (legal_auto (b t i) J)) ‹Plot x›)) (by exact fun I_1 => Plot.app (Plot.app (lb' I_1) (legal_auto (t + 1) I_1)) (legal_auto i I_1)),ravg_add
        (by exact fun I_1 => Plot.app (Plot.app (lb' I_1) (legal_auto t I_1)) (legal_auto (a t i) I_1)) (by exact fun I_1 => Plot.app (Plot.app (lb' I_1) (legal_auto t I_1)) (legal_auto (b t i) I_1))]
      simp [bad,p]
    · obtain ⟨A,B,C⟩ : ok t (a t i) s ∧ ok t (b t i) s ∧ ok (t+1) i s := by
        unfold bad at g; split_ifs at g <;> norm_num at g; exact ⟨‹_›,‹_›,‹_›⟩
      exact near_round mx (rd t k.le _ s A) (rd t k.le _ s B) (choices s t)
        (h.step t k i s ▸ rd (t+1) (by (suffices q0 : ∀ (x58 : ℕ), ∀ {x59 : ℕ}, (x58 < x59) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x58 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x59 from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                                             have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                             have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                             have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@instAddHy._proof_1 ℕ instAddNat t 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q2 (q9.run i) + 1)
                                             (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                                             have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _ (q10 q17)) :);
                                             (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ k _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                           exact Transfer.doneClose _ _ q24); rename_i qc0; clear n qc0 ensemble nc mn y h ok lo p c ly z lz rz cz Y lY read rd t k bad lb' bp s g A B C; intro t n k); omega) _ s C)

end OAI.NumberTheory.RankCircuits.XTR.Vertical
