-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Mark

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

/-- Overlap length: X upper or lower, Y upper (threshold `strip`). -/
def topHit (X Y : V.Flag) :=
  (X.cut strip ⊓ Y.cut strip).leak ⊥ + (Y.cut strip).leak (X.cut (-strip))

/-- Overlap length: X upper or lower, Y lower. -/
def bottomHit (X Y : V.Flag) :=
  (X.cut strip).leak (Y.cut (-strip)) +
  (⊤ : V.Sub).leak (X.cut (-strip) ⊔ Y.cut (-strip))

theorem legal_topHit : Legal (@topHit G κ C) := by unfold topHit; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Scale.legal_add J_2) (Plot.app (Plot.app (Plot.app
                                                     (Sub.legal_leak J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app
                                                     (Sub.legal_inf J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app
                                                     (Flag.legal_cut J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                     (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto strip J_2))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J_2) (Plot.app
                                                     (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto strip J_2)))) (Plot.app (Sub.legal_bot J_2)
                                                     (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.app (Plot.app (Sub.legal_leak J_2)
  (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto strip J_2))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto (-strip) J_2)))
theorem legal_bottomHit : Legal (@bottomHit G κ C) := by unfold bottomHit; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Scale.legal_add J_2) (Plot.app (Plot.app
                                                           (Plot.app (Sub.legal_leak J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app
                                                           (Plot.app (Flag.legal_cut J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                           (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto strip J_2))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J_2) (Plot.app
                                                           (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto (-strip) J_2)))) (Plot.app (Plot.app
  (Plot.app (Sub.legal_leak J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Sub.legal_top J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto (-strip) J_2))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto (-strip) J_2))))

theorem topHit_nn (X Y : V.Flag) : 0 ≤ topHit X Y := add_nonneg (Sub.leak_nonneg ..) (Sub.leak_nonneg ..)
theorem bottomHit_nn (X Y : V.Flag) : 0 ≤ bottomHit X Y := add_nonneg (Sub.leak_nonneg ..) (Sub.leak_nonneg ..)

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I] {X Y : I → V.Flag} {m : G.R}

/-- Tiny expected overlap, normalized. -/
def Quiet (m : G.R) (X Y : I → V.Flag) :=
  Small pebble m (ravg fun i => topHit (X i) (Y i)) ∧
  Small pebble m (ravg fun i => bottomHit (X i) (Y i))

theorem Quiet.faces (q : Quiet m X Y) {lx : Legal X} {ly : Legal Y} :
    mark m X strip lx ≤ mark m Y (-strip) ly := by
  rw [mark_le, neg_neg]
  refine ⟨leak_low (la := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (legal_auto strip J))
    (lb := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (ly J) ‹Plot x›)) (legal_auto (-strip) J)) q.2 ?_,leak_low
    (la := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (ly J) ‹Plot x›)) (legal_auto strip J))
    (lb := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (legal_auto (-strip) J)) q.1 ?_⟩
  · (suffices qqq0 : ∀ (i : NSA.Obj.El I), Sub.leak ((X i).cut strip) ((Y i).cut (-strip)) ≤ bottomHit (X i) (Y i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2
        have qq10 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El I) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq1 :); have qq5 := (Plot.app (Plot.app (@Flag.legal_cut G κ C qq1) qq4)
          (Plot.app (lx qq1) qq3) :); have qq6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) strip qq1 :); have qq7 := (Plot.app (Plot.app (@Sub.legal_leak G κ C qq1) qq4) (Plot.app qq5 qq6) :); have qq8 := (Plot.app (Plot.app
          (@Flag.legal_cut G κ C qq1) qq4) (Plot.app (ly qq1) qq3) :); have qq9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (-strip) qq1 :); (Plot.app qq7 (Plot.app qq8 qq9) :)
        have qq11 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak
          ((X i).cut strip) ((Y i).cut (-strip))) qq10
        have qq12 := @instHFiniteOfTestable _ qqi1
        let qq13 := HDist.measure (HDist.unif I)
        have qq14 := @HMeasure.slim_of_testable _ qq13 qqi1
        have qq15 := @instModMassMeasure I G (HDist.unif I)
        have qq16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval qq13) (fun i => Sub.leak ((X i).cut strip) ((Y i).cut (-strip))) qq11
        have qq22 := fun (qq17 : Probe) (qq18 : NSA.Obj.El qq17.obj → NSA.Obj.El I) (qq19 : Plot qq18) => have qq20 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq17 :); have qq21 := (Plot.app (Plot.app
          (@legal_bottomHit G κ C qq17) qq20) (Plot.app (lx qq17) qq19) :); (Plot.app qq21 (Plot.app (ly qq17) qq19) :)
        have qq23 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => bottomHit (X i)
          (Y i)) qq22
        have qq24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval qq13) (fun i => bottomHit (X i) (Y i)) qq23
        have qq25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq14 qq15 _ (@instSupportSupp I qq13)
        have qq26 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq16 qq24 True.intro qqq0)); intro; exact le_add_of_nonneg_right (Sub.leak_nonneg ..)
  · (suffices qqq0 : ∀ (i : NSA.Obj.El I), Sub.leak ((Y i).cut strip) ((X i).cut (-strip)) ≤ topHit (X i) (Y i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2
        have qq10 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El I) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq1 :); have qq5 := (Plot.app (Plot.app (@Flag.legal_cut G κ C qq1) qq4)
          (Plot.app (ly qq1) qq3) :); have qq6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) strip qq1 :); have qq7 := (Plot.app (Plot.app (@Sub.legal_leak G κ C qq1) qq4) (Plot.app qq5 qq6) :); have qq8 := (Plot.app (Plot.app
          (@Flag.legal_cut G κ C qq1) qq4) (Plot.app (lx qq1) qq3) :); have qq9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (-strip) qq1 :); (Plot.app qq7 (Plot.app qq8 qq9) :)
        have qq11 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak
          ((Y i).cut strip) ((X i).cut (-strip))) qq10
        have qq12 := @instHFiniteOfTestable _ qqi1
        let qq13 := HDist.measure (HDist.unif I)
        have qq14 := @HMeasure.slim_of_testable _ qq13 qqi1
        have qq15 := @instModMassMeasure I G (HDist.unif I)
        have qq16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval qq13) (fun i => Sub.leak ((Y i).cut strip) ((X i).cut (-strip))) qq11
        have qq22 := fun (qq17 : Probe) (qq18 : NSA.Obj.El qq17.obj → NSA.Obj.El I) (qq19 : Plot qq18) => have qq20 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq17 :); have qq21 := (Plot.app (Plot.app (@legal_topHit G κ C qq17) qq20)
          (Plot.app (lx qq17) qq19) :); (Plot.app qq21 (Plot.app (ly qq17) qq19) :)
        have qq23 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => topHit (X i) (Y i)) qq22
        have qq24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval qq13) (fun i => topHit (X i) (Y i)) qq23
        have qq25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq14 qq15 _ (@instSupportSupp I qq13)
        have qq26 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq16 qq24 True.intro qqq0)); intro; exact le_add_of_nonneg_left (Sub.leak_nonneg ..)

theorem Quiet.disj (q : Quiet m X Y) {lx : Legal X} {ly : Legal Y} :
    mark m X strip lx ⊓ mark m Y strip ly ≤ ⊥ := by
  rw [mark_disjoint]
  refine ⟨leak_low (la := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›))
                               (legal_auto strip J))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (ly J) ‹Plot x›)) (legal_auto strip J)))
    (lb := by exact fun I_1 => plot_fun fun J r x a => legal_auto ⊥ J) q.1 ?_,leak_low (la := by exact fun I_1 => plot_fun fun J r x a => legal_auto ⊤ J)
    (lb := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (legal_auto (-strip) J)))
                (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (ly J) ‹Plot x›)) (legal_auto (-strip) J))) q.2 ?_⟩
  · (suffices qqq0 : ∀ (i : NSA.Obj.El I), Sub.leak ((X i).cut strip ⊓ (Y i).cut strip) ⊥ ≤ topHit (X i) (Y i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2
        have qq11 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El I) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq1 :); have qq5 := (Plot.app (Plot.app (@Flag.legal_cut G κ C qq1) qq4)
          (Plot.app (lx qq1) qq3) :); have qq6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) strip qq1 :); have qq7 := (Plot.app (Plot.app (@Sub.legal_inf G κ C qq1) qq4) (Plot.app qq5 qq6) :); have qq8 := (Plot.app (Plot.app
          (@Flag.legal_cut G κ C qq1) qq4) (Plot.app (ly qq1) qq3) :); have qq9 := (Plot.app (Plot.app (@Sub.legal_leak G κ C qq1) qq4) (Plot.app qq7 (Plot.app qq8 qq6)) :); have qq10 := (@legal_auto _ _ _
          (@Sub.instAllLegal G κ C V) ⊥ qq1 :); (Plot.app qq9 qq10 :)
        have qq12 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak
          ((X i).cut strip ⊓ (Y i).cut strip) ⊥) qq11
        have qq13 := @instHFiniteOfTestable _ qqi1
        let qq14 := HDist.measure (HDist.unif I)
        have qq15 := @HMeasure.slim_of_testable _ qq14 qqi1
        have qq16 := @instModMassMeasure I G (HDist.unif I)
        have qq17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval qq14) (fun i => Sub.leak ((X i).cut strip ⊓ (Y i).cut strip) ⊥) qq12
        have qq23 := fun (qq18 : Probe) (qq19 : NSA.Obj.El qq18.obj → NSA.Obj.El I) (qq20 : Plot qq19) => have qq21 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq18 :); have qq22 := (Plot.app (Plot.app (@legal_topHit G κ C qq18) qq21)
          (Plot.app (lx qq18) qq20) :); (Plot.app qq22 (Plot.app (ly qq18) qq20) :)
        have qq24 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => topHit (X i) (Y i)) qq23
        have qq25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval qq14) (fun i => topHit (X i) (Y i)) qq24
        have qq26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq15 qq16 _ (@instSupportSupp I qq14)
        have qq27 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq17 qq25 True.intro qqq0)); intro; exact le_add_of_nonneg_right (Sub.leak_nonneg ..)
  · (suffices qqq0 : ∀ (i : NSA.Obj.El I), Sub.leak ⊤ ((X i).cut (-strip) ⊔ (Y i).cut (-strip)) ≤ bottomHit (X i) (Y i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2
        have qq11 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El I) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq1 :); have qq5 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) ⊤ qq1 :);
          have qq6 := (Plot.app (Plot.app (@Sub.legal_leak G κ C qq1) qq4) qq5 :); have qq7 := (Plot.app (Plot.app (@Flag.legal_cut G κ C qq1) qq4) (Plot.app (lx qq1) qq3) :); have qq8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ))
          (-strip) qq1 :); have qq9 := (Plot.app (Plot.app (@Sub.legal_sup G κ C qq1) qq4) (Plot.app qq7 qq8) :); have qq10 := (Plot.app (Plot.app (@Flag.legal_cut G κ C qq1) qq4) (Plot.app (ly qq1) qq3) :); (Plot.app qq6 (Plot.app qq9
          (Plot.app qq10 qq8)) :)
        have qq12 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak ⊤ ((X i).cut
          (-strip) ⊔ (Y i).cut (-strip))) qq11
        have qq13 := @instHFiniteOfTestable _ qqi1
        let qq14 := HDist.measure (HDist.unif I)
        have qq15 := @HMeasure.slim_of_testable _ qq14 qqi1
        have qq16 := @instModMassMeasure I G (HDist.unif I)
        have qq17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval qq14) (fun i => Sub.leak ⊤ ((X i).cut (-strip) ⊔ (Y i).cut (-strip))) qq12
        have qq23 := fun (qq18 : Probe) (qq19 : NSA.Obj.El qq18.obj → NSA.Obj.El I) (qq20 : Plot qq19) => have qq21 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq18 :); have qq22 := (Plot.app (Plot.app
          (@legal_bottomHit G κ C qq18) qq21) (Plot.app (lx qq18) qq20) :); (Plot.app qq22 (Plot.app (ly qq18) qq20) :)
        have qq24 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => bottomHit (X i)
          (Y i)) qq23
        have qq25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval qq14) (fun i => bottomHit (X i) (Y i)) qq24
        have qq26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq15 qq16 _ (@instSupportSupp I qq14)
        have qq27 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq17 qq25 True.intro qqq0)); intro; exact le_add_of_nonneg_left (Sub.leak_nonneg ..)

theorem Quiet.reindex (q : Quiet m X Y) (p : HPerm I)
    (lx : Legal X) (ly : Legal Y) :
    Quiet m (fun i => X (p i)) (fun i => Y (p i)) := by
  unfold Quiet
  rw [ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_topHit J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (ly J) ‹Plot x›)) p (fun i => topHit (X i) (Y i)),ravg_equiv
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_bottomHit J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (ly J) ‹Plot x›)) p (fun i => bottomHit (X i) (Y i))]
  exact q
