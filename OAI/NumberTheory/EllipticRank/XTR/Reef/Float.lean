-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Ex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

/-- Contraction for excess (allowing a mass multiplier c).
Not assuming preservation of origin or gaps. Used to propagate Surf. -/
structure Float {W : C.Obj} (F : V.Flag → W.Flag) (c : G.R) : Prop where
  legal : Legal F
  mod : ledgerD.Mod c.val
  one : 1 ≤ c
  dim : W.dim ≤ c*V.dim
  excess : ∀ Y Z r, (F Y).excess (F Z) r ≤ c*Y.excess Z r
  bound (a : ℝˢ) (ma : ledgerD.Mod a) (na : 1 ≤ a) :
    ∃ b : ℝˢ, ledgerD.Mod b ∧ 1 ≤ b ∧
      ∀ Y : V.Flag, Y.Within (-a) a → (F Y).Within (-b) b

theorem Float.surf {W : C.Obj} {F : V.Flag → W.Flag} {c : G.R} (k : Float F c)
    (h : Surf T f X m) {L : Scale} (le : L ≤ T) :
    Surf L f (fun S x => F (X S x)) (c*m) := by
  have lf : Legal F := k.legal
  have lx : Legal X := h.legal
  let Y S x := F (X S x)
  have ly : Legal Y := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (lf J_1) (Plot.app (Plot.app (lx J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
    (plot_id J_1)))) ‹Plot x_1›)
  have cn : 0 < c := zero_lt_one.trans_le k.one
  have compare {x y : G.R} (nn : 0 ≤ y) (d : y ≤ c*x) :
      0 ≤ (y/(c*m)).val ∧ (y/(c*m)).val ≤ (x/m).val := by
    have p : 0 < c*m := mul_pos cn h.pos
    have u : y/(c*m) ≤ x/m :=
      (div_le_div_of_nonneg_right d p.le).trans
        (mul_div_mul_left x m cn.ne').le
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.R.val (y / (c * m))
     have q3 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ (@Scale.instIsStrictOrderedRingR G)
     have q4 := @PosMulReflectLE.toPosMulReflectLT _ _ _ (@PosMulStrictMono.toPosMulReflectLE _ _ _ _ q3)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     have q6 := @Iff.mp _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 } true false (Scale.R.val y / Scale.R.val (c * m))) (@RTrop.le G 0 (y / (c * m))) (@div_nonneg _ _ _ q4 _ _ nn (LT.lt.le p))
     have q7 := @And.intro (0 ≤ q2) _ q6 (@Iff.mp _ _ (@RTrop.le G _ _) u)
     have q8 := fun (q1 : ¬(0 ≤ q2 ∧ q2 ≤ Scale.R.val (x / m))) => q1 q7
     exact Classical.byContradiction q8)
  have tail S r : ex (Y S) (Y ∅) r ≤ c*ex (X S) (X ∅) r := by
    unfold ex; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), Flag.excess (Y S i) (Y ∅ i) r ≤ c * Flag.excess (X S i) (X ∅ i) r from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (Plot.app (@Flag.legal_excess G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q1) :);
                     have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) S q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q1 :); have q7 := (Plot.app (Plot.app q4 (Plot.app (Plot.app (ly q1) q5) q3))
                     (Plot.app (Plot.app (ly q1) q6) q3) :); (Plot.app q7 (@legal_auto _ _ _ (Scale.instAllLegalR G) r q1) :)
                   have q10 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                     Flag.excess (Y S i) (Y ∅ i) r) q9
                   have q11 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                   have q12 := @instHFiniteProdObj _ _ q11 (instHFiniteHFin extent)
                   have q13 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                   have q14 := @instHFiniteOfTestable _ (@instTestableOfAir _ q13)
                   have q15 := @instHFiniteArr _ _ q14 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                   have q16 := @instHFiniteArr _ _ q12 q15
                   have q17 := @tape_nonempty A Reed
                   let q18 := HDist.measure (HDist.unif (Sea A))
                   have q19 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                   have q20 := @Scale.instSmallProdObj _ _ _ q19 instSmallRootSheet
                   have q21 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                   have q22 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q21)
                   have q23 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q20 q22)
                   have q24 := @HMeasure.slim_of_testable _ q18 q23
                   have q25 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                   have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q18) (fun i => Flag.excess (Y S i) (Y ∅ i) r) q10
                   have q36 := fun (q27 : Probe) (q28 : NSA.Obj.El q27.obj → NSA.Obj.El (Sea A)) (q29 : Plot q28) => have q30 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q27 :); have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                     (HFinset A)) S q27 :); have q32 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q27) q30) (Plot.app (Plot.app (lx q27) q31) q29) :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q27 :);
                     have q34 := (Plot.app q32 (Plot.app (Plot.app (lx q27) q33) q29) :); (Plot.app q34 (@legal_auto _ _ _ (Scale.instAllLegalR G) r q27) :)
                   have q37 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                     Flag.excess (X S i) (X ∅ i) r) q36
                   have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q18) (fun i => Flag.excess (X S i) (X ∅ i) r) q37
                   have q39 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q24 q25 _ (@instSupportSupp (Sea A) q18)
                   have q40 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q26 (Sums.mul_left _ c q38) True.intro q0)); intro; exact k.excess ..
  have dist (S T') (p : HPerm (Sea A))
      (t : Small T m (d2 (X S) (fun x => X T' (p x)))) :
      Small L (c*m) (d2 (Y S) (fun x => Y T' (p x))) := by
    have d : d2 (Y S) (fun x => Y T' (p x)) ≤ c*d2 (X S) (fun x => X T' (p x)) := by
      rw [← ex_zero,← ex_zero]; unfold ex; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), Flag.excess (Y S i) ((fun x => Y T' (HEquiv.eval p x)) i) 0 ≤ c * Flag.excess (X S i) ((fun x => X T' (HEquiv.eval p x)) i) 0 from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               have q9 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                                               let q10 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Sea A) (Sea A)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                 (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) p
                                               have q15 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (Plot.app (@Flag.legal_excess G κ C q1) (@legal_auto _ _ _
                                                 (@Obj.instAllLegal G κ C) W q1) :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) S q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) T' q1 :);
                                                 have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 (Sea A) (Sea A) p (q2 q7) :); have q11 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q9 q10 q1) q3 :);
                                                 have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (ly q1) q6) (fun i => HEquiv.eval p (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q13 := (Plot.app (Plot.app q4 (Plot.app
                                                 (Plot.app (ly q1) q5) q3)) q12 :); (Plot.app q13 (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q1) :)
                                               have q16 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x =>
                                                 Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (Y S i) (Y T' (HEquiv.eval p i)) 0) q15
                                               have q17 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                               have q18 := @Scale.instSmallProdObj _ _ _ q17 instSmallRootSheet
                                               have q19 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                               have q20 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q19)
                                               have q21 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q18 q20)
                                               have q22 := @instHFiniteOfTestable _ q21
                                               have q23 := @tape_nonempty A Reed
                                               let q24 := HDist.measure (HDist.unif (Sea A))
                                               have q25 := @HMeasure.slim_of_testable _ q24 q21
                                               have q26 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                                               have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q24) (fun i => Flag.excess (Y S i) (Y T' (HEquiv.eval p i)) 0) q16
                                               have q41 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El (Sea A)) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q28 :);
                                                 have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) S q28 :); have q33 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q28) q31) (Plot.app (Plot.app (lx q28) q32) q30) :);
                                                 have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) T' q28 :); have q37 := (fun (q35 : NSA.Obj.El q28.obj) => @HEquiv.eval._proof_1 (Sea A) (Sea A) p (q29 q35) :);
                                                 have q38 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q9 q10 q28) q30 :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (lx q28) q34) (fun i => HEquiv.eval p
                                                 (q29 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q38) :); (Plot.app (Plot.app q33 q39) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q28) :)
                                               have q42 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x =>
                                                 Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X S i) (X T' (HEquiv.eval p i)) 0) q41
                                               have q43 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q24) (fun i => Flag.excess (X S i) (X T' (HEquiv.eval p i)) 0) q42
                                               have q44 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q26 _ (@instSupportSupp (Sea A) q24)
                                               have q45 := @Scale.instIsStrictOrderedRingR G
                                               exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q27 (Sums.mul_left _ c q43) True.intro q0)); intro; exact k.excess ..
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
     have q3 := @Scale.instSmallProdObj _ _ _ q2 instSmallRootSheet
     have q4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
     have q5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q4)
     have q6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q3 q5)
     have q7 := @tape_nonempty A Reed
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q11 := Scale.R.val ((d2 (Y S) fun x => Y T' (HEquiv.eval p x)) / (c * m))
     let q12 := Scale.R.val ((d2 (X S) fun x => X T' (HEquiv.eval p x)) / m)
     have q15 := fun (q13 : Probe) => have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) S q13 :); (Plot.app (ly q13) q14 :)
     have q25 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
     have q31 := fun (q16 : Probe) => have q29 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q16.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El (Sea A)) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl
       (HFinset A)) T' q17 :); have q24 := (fun (q22 : NSA.Obj.El q17.obj) => @HEquiv.eval._proof_1 (Sea A) (Sea A) p (q19 q22) :); have q26 := (@legal_auto _ _ _ q25 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
       ρ.1.2 ≃ ρ.2) (HEquiv (Sea A) (Sea A)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A))
       (Sea A)) p) q17 :); have q27 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q26 q20 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (ly q17) q21) (fun i => HEquiv.eval p (q19 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q27) :) :);
       (@plot_fun q16 (fun i => NSA.Obj.El (Sea A)) (fun i x => Obj.Flag W) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn (Sea A)) (fun i x => Flag.instLawSpace) (fun i x => Y T' (HEquiv.eval p x)) q29 :)
     have q32 := And.right (compare (@d2_nn _ _ _ _ _ q6 q7 _ _ q15 q31) d)
     have q33 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q11 q12)) (Tropic.Op.leSub q10 q11 q12) q32
     let q34 := Tropic.Step.cost q10 (Scale.v L)
     let q35 := Tropic.Step.one q10
     have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q37 : (Tropic.Basis q10) := { base := 11, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q34) fun h => q35) (Tropic.fork q10 2 (fun h => Scale.v L) fun h => q12)) (Tropic.fork q10 5 (Tropic.fork q10 4
       (fun h => q11) fun h => Tropic.Op.sub q10 q11 q12) (Tropic.fork q10 6 (fun h => 2) fun h => Tropic.Op.sub q10 2 (Scale.v L))) }
     have q38 := Tropic.spot_intro q10 q37 5 (Tropic.Op.sub q10 q11 q12) 11 rfl rfl
     have q44 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v T) q35 q12) (@Iff.refl _) t
     let q52 := Tropic.Step.two q10
     have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q37 1 q35 11 rfl rfl)
     have q54 := Tropic.Mag.ofUnit _ _ (Scale.v T) _ (Tropic.Mag.negUnit _ _ _ q53)
     have q55 := Tropic.spot_intro q10 q37 2 (Scale.v L) 11 rfl rfl
     have q59 := fun (q57 : Tropic.Good q10 false false q34) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
     have q68 := Tropic.Lin.ofZero _ _ true q35 _ (@Tropic.Lin.rzPlus q10 q37 _ (@Tropic.Lin.rscale q10 q37 _ _ (@Tropic.spot_intro q10 q37 6 _ 11 rfl rfl) q35 _ (Tropic.spot_intro q10 q37 1 q35 11 rfl rfl) 1 2 (@Tropic.Op.castRow q10 2)) _
       (@Tropic.Lin.radd q10 q37 _ _ (@Tropic.spot_intro q10 q37 7 _ 11 rfl rfl) _ _ q55 _ _ (@Tropic.spot_intro q10 q37 6 _ 11 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
     have q69 := Tropic.spot_intro q10 q37 7 (Tropic.Op.sub q10 2 (Scale.v L)) 11 rfl rfl
     have q70 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 2 (Scale.v L))) (Tropic.Op.leSub q10 2 (Scale.v L)) (Scale.two_le L)
     have q73 := fun (q67 : ¬Tropic.Promo q10 true q35 (Scale.v L)) => have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q55 q67) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q69 q70) :); (Tropic.Lin.finish q10 q37 true q35 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q10 q37 1 q35 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q71) 1
                                                                           (@Tropic.checked q10 q37 _ 11 rfl rfl) (Tropic.Step.pos_one q10) :)
     have q74 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73)
     have q75 := Tropic.Step.cmp_link _ q52 _ _ q74 (Tropic.Step.cmp_z _ _ _ _ q44)
     have q76 := Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q10 q37 1 q35 11 rfl rfl) le q75 (Tropic.Mag.rootMark q10 (Scale.v T))
     have q80 := Tropic.checked q10 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) 11 rfl rfl
     have q82 := fun (q1 : ¬Small L (c * m) (d2 (Y S) fun x => Y T' (HEquiv.eval p x))) => have q43 := (fun (q42 : ¬Tropic.Cmp q10 (Scale.v L) q35 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q42) :); have q47 := (fun
       (q41 : Tropic.Good q10 true true q11) => have q45 := (Tropic.Step.sign_zero q10 q11 (@And.left _ _ (compare (@d2_nn _ _ _ _ _ q6 q7 _ _ q15 q31) d)) q41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43)
       (Tropic.Step.cmp_z _ _ _ _ q44) q45 :) :); have q49 := (fun (q8 : ¬Tropic.Promo q10 true q11 q12) => have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (@Tropic.Lin.ofNotPromo q10 _ q11 _ q12 _
       (@Tropic.spot_intro q10 _ 3 q12 11 rfl rfl) q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q38 q33) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 _ _ q11 _
       (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 5 _ 11 rfl rfl) q12 _ (@Tropic.spot_intro q10 _ 3 q12 11 rfl rfl) q11 _ (@Tropic.spot_intro q10 _ 4 q11 11 rfl rfl) (@Tropic.Op.subRow q10 q11 q12))) _ q39 :);
       (Tropic.Lin.finish q10 q37 true q11 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q10 _ 4 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
       (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q40 0
       (@Tropic.checked q10 q37 _ 11 rfl rfl) q47 :) :); have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43)
       (Tropic.Step.cmp_z _ _ _ _ q44) :); have q63 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q10 q37 4 q11 11 rfl rfl) _ _ (Tropic.spot_intro q10 q37 3 q12 11 rfl rfl) q50 q51 (Tropic.Mag.twoMark q10 (Scale.v T)) :);
       have q65 := (fun (q56 : Tropic.Cmp q10 q52 q34 q35) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q37 0 q34 11 rfl rfl) _ _ (Tropic.spot_intro q10 q37 1 q35 11 rfl rfl) q56 q59 (Tropic.Mag.twoMark q10
       (Scale.v T)) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q37 0 q34 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q54 _ q60) (@Tropic.checked q10 q37 _ 11 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q10 q37 1 q35 11 rfl rfl) _ _ (Tropic.spot_intro q10 q37 4 q11 11 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44) q61 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q10 q37 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q10 q37 1 q35 11 rfl rfl) q44 (Tropic.Step.cmp_link _ q52 _ _ q50 q51) _ (Tropic.Mag.plus _ _ _ _ q62 _ q63) (@Tropic.checked q10 q37 _ 11 rfl rfl) :);
       (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q10 q37 0 q34 11 rfl rfl) _ _ q55 (Tropic.Step.cost_ub _ _ q65) q59 (Tropic.Mag.twoMark q10 (Scale.v T)) :);
       have q77 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q66 _ q76) :); have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q37 0 q34 11 rfl rfl) _ q77 (@Tropic.checked q10 q37 _ 11 rfl rfl) :);
       have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q37 1 q35 11 rfl rfl) _ _ (Tropic.spot_intro q10 q37 4 q11 11 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44) q78 :);
       have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q37 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q10 q37 1 q35 11 rfl rfl) q44 (Tropic.Step.cmp_link _ q52 _ _ q50 q51) _ (Tropic.Mag.plus _ _ _ _ q79 _ q63) q80 :);
       (Tropic.Mag.finish _ _ q81 :)
     exact Classical.byContradiction q82)
  change Surf L f Y _
  refine ⟨h.coarse,by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q2 := Scale.R.val (Obj.dim W)
                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                       let q6 := Q 510000000
                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
                       let q9 := Scale.v ledgerD
                       let q10 := Tropic.Step.one q5
                       have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@QS_cmp _)) q8
                       let q12 := Scale.R.val c * Scale.R.val (Obj.dim V)
                       have q13 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val c)) (Tropic.fork q5 3 (fun h => Scale.R.val (Obj.dim V))
                         (Tropic.fork q5 4 (fun h => q12) fun h => Tropic.Op.sub q5 q2 q12)) }) 0 q10 13 rfl rfl
                       have q14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q13)
                       have q16 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val c)) (Tropic.fork q5 3 (fun h => Scale.R.val (Obj.dim V))
                         (Tropic.fork q5 4 (fun h => q12) fun h => Tropic.Op.sub q5 q2 q12)) }) 5 (Tropic.Op.sub q5 q2 q12) 13 rfl rfl
                       have q17 := Iff.mp (@RTrop.le G (Obj.dim W) (c * Obj.dim V)) (dim k)
                       have q18 := @Iff.mp (q2 ≤ Scale.R.val (c * Obj.dim V)) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q12)) (Tropic.Op.leSub q5 q2 q12) q17
                       have q22 := @Iff.mp _ (Tropic.Good q5 true false q2) (@RTrop.le G 0 (Obj.dim W)) (@dim_nonneg G κ C W)
                       let q28 := Tropic.Step.two q5
                       have q30 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val c)) (Tropic.fork q5 3 (fun h => Scale.R.val (Obj.dim V))
                         (Tropic.fork q5 4 (fun h => q12) fun h => Tropic.Op.sub q5 q2 q12)) }) 2 (Scale.R.val c) 13 rfl rfl
                       have q31 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val c)) (Tropic.fork q5 3 (fun h => Scale.R.val (Obj.dim V))
                         (Tropic.fork q5 4 (fun h => q12) fun h => Tropic.Op.sub q5 q2 q12)) }) 3 (Scale.R.val (Obj.dim V)) 13 rfl rfl
                       have q32 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val c)) (Tropic.fork q5 3 (fun h => Scale.R.val (Obj.dim V))
                         (Tropic.fork q5 4 (fun h => q12) fun h => Tropic.Op.sub q5 q2 q12)) }) 4 q12 13 rfl rfl
                       have q34 := Tropic.Mag.ofUnit q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val c)) (Tropic.fork q5 3 (fun h => Scale.R.val (Obj.dim V))
                         (Tropic.fork q5 4 (fun h => q12) fun h => Tropic.Op.sub q5 q2 q12)) }) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q14
                       have q48 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val c)) (Tropic.fork q5 3 (fun h => Scale.R.val (Obj.dim V))
                         (Tropic.fork q5 4 (fun h => q12) fun h => Tropic.Op.sub q5 q2 q12)) }) 1 q2 13 rfl rfl
                       have q49 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val c)) (Tropic.fork q5 3 (fun h => Scale.R.val (Obj.dim V))
                         (Tropic.fork q5 4 (fun h => q12) fun h => Tropic.Op.sub q5 q2 q12)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))))) 13 rfl rfl
                       have q51 := fun (q1 : ¬Scale.Mod ledgerD q2) => have q24 := (fun (q21 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 q9 q2 q10 q1 (Tropic.Step.sign_zero _ _ q22 q21) :); have q26 := (fun
                         (q15 : ¬Tropic.Promo q5 true q2 q12) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (@Tropic.Lin.ofNotPromo q5 _ q2 _ q12 _
                         (@Tropic.spot_intro q5 _ 4 q12 13 rfl rfl) q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q16 q18) :); have q20 := (Tropic.Lin.plus _ _ _ _ _
                         (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 13 rfl rfl) q12 _ (@Tropic.spot_intro q5 _ 4 q12 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl)
                         (@Tropic.Op.subRow q5 q2 q12))) _ q19 :); (Tropic.Lin.finish q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val c)) (Tropic.fork q5 3
                         (fun h => Scale.R.val (Obj.dim V)) (Tropic.fork q5 4 (fun h => q12) fun h => Tropic.Op.sub q5 q2 q12)) }) true q2 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q20 0 (@Tropic.checked q5 _ _ 13 rfl rfl) q24 :) :); have q27 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26) :);
                         have q29 := (Tropic.Step.cmp_link _ q28 _ _ q27 (Tropic.Step.cmp_z q5 q9 q2 q10 q1) :); have q33 := (Tropic.Mag.ofMul _ _ _ _ q30 _ _ q31 _ _ q32 (@Eq.refl (Hy ℝ) q12) q29 :);
                         have q35 := (Tropic.Mag.ofUnit _ _ q9 _ q33 :); have q39 := (fun (q36 : Tropic.Good q5 false false (Scale.R.val c)) => have q37 := (Tropic.Step.prod_left q5 (Scale.R.val c) (Scale.R.val (Obj.dim V)) q12 rfl q36 :);
                         (Tropic.Step.cmp_link _ q28 _ _ q27 (Tropic.Step.cmp_z q5 q9 q2 q10 q1) q37 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q13 (mod k) q39 (Tropic.Mag.rootMark q5 q9) :); have q44 := (fun
                         (q41 : Tropic.Good q5 false false (Scale.R.val (Obj.dim V))) => have q42 := (Tropic.Step.prod_right q5 (Scale.R.val c) (Scale.R.val (Obj.dim V)) q12 rfl q41 :); (Tropic.Step.cmp_link _ q28 _ _ q27
                         (Tropic.Step.cmp_z q5 q9 q2 q10 q1) q42 :) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q13 (@Surf.mass _ _ _ _ _ qi1 _ _ _ _ h) q44 (Tropic.Mag.rootMark q5 q9) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _
                         (@Tropic.Mag.weak q5 _ q9 q28 q2 _ (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) q12 _ q32 q27 (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (@Tropic.Mag.twoMark q5 q9)) :); have q47 := (Tropic.Mag.plus _ _ _ _
                         (Tropic.Mag.plus _ _ _ _ q34 _ q35) _ (Tropic.Mag.plus _ _ _ _ q40 _ q46) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q48 q1 q11 _ q47 q49 :); (Tropic.Mag.finish _ _ q50 :)
                       exact Classical.byContradiction q51),
    mul_pos cn h.pos, by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := Q 510000000
                          have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                          let q8 := Tropic.Step.one q4
                          have q9 := Tropic.Step.cmp_link q4 (Scale.v ledgerD) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
                          let q10 := Scale.R.val c * Scale.R.val m
                          have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q10) (Tropic.fork q4 2 (fun h => Scale.R.val c) fun h => Scale.R.val m) }) 0 q8 11 rfl rfl
                          have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                          have q25 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q10) (Tropic.fork q4 2 (fun h => Scale.R.val c) fun h => Scale.R.val m) }) 1 q10 11 rfl rfl
                          have q26 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q10) (Tropic.fork q4 2 (fun h => Scale.R.val c) fun h => Scale.R.val m) }) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                          have q28 := fun (q1 : ¬Scale.Mod ledgerD (Scale.R.val (c * m))) => have q13 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v ledgerD) _ q12) _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofMul q4 _ _ _
                            (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q10 _ (@Tropic.spot_intro q4 _ 1 q10 11 rfl rfl) rfl (@Tropic.Step.cmp_z q4 _ q10 q8 q1))) :); have q17 := (fun
                            (q14 : Tropic.Good q4 false false (Scale.R.val m)) => have q15 := (Tropic.Step.prod_right q4 (Scale.R.val c) (Scale.R.val m) q10 rfl q14 :); (Tropic.Step.cmp_z q4 (Scale.v ledgerD) q10 q8 q1 q15 :) :);
                            have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q11 (@Surf.size _ _ _ _ _ qi1 _ _ _ _ h) q17 (Tropic.Mag.rootMark q4 (Scale.v ledgerD)) :); have q22 := (fun
                            (q19 : Tropic.Good q4 false false (Scale.R.val c)) => have q20 := (Tropic.Step.prod_left q4 (Scale.R.val c) (Scale.R.val m) q10 rfl q19 :); (Tropic.Step.cmp_z q4 (Scale.v ledgerD) q10 q8 q1 q20 :) :);
                            have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ q11 (mod k) q22 (Tropic.Mag.rootMark q4 (Scale.v ledgerD)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q13 _
                            (Tropic.Mag.plus _ _ _ _ q18 _ q23) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q25 q1 q9 _ q24 q26 :); (Tropic.Mag.finish _ _ q27 :)
                          exact Classical.byContradiction q28),
    by (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q3 := Scale.v ledgerD
        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
        let q7 := Tropic.Step.one q6
        have q10 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val c * Scale.R.val m) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.R.val c) (Tropic.fork q6 3 (fun h => Scale.R.val m)
          fun h => Tropic.Op.sub q6 q7 (Scale.R.val c))) }) 4 (Tropic.Op.sub q6 q7 (Scale.R.val c)) 11 rfl rfl
        have q11 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val c)) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 (Scale.R.val c))) (Tropic.Op.leSub q6 q7 (Scale.R.val c)) (Iff.mp (@RTrop.le G 1 c) (one k))
        have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val c * Scale.R.val m) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.R.val c) (Tropic.fork q6 3 (fun h => Scale.R.val m)
          fun h => Tropic.Op.sub q6 q7 (Scale.R.val c))) }) 2 (Scale.R.val c) 11 rfl rfl
        have q16 := fun (q9 : ¬Tropic.Promo q6 true q7 (Scale.R.val c)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q9) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) _ _
          (@Tropic.spot_intro q6 _ 2 _ 11 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) (@Tropic.Op.subRow q6 q7 _))) _ q13 :);
          (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val c * Scale.R.val m) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.R.val c) (Tropic.fork q6 3 (fun h => Scale.R.val m) fun h =>
             Tropic.Op.sub q6 q7 (Scale.R.val c))) }) true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
             (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q14 0
             (@Tropic.checked q6 _ _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
        have q17 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q16)
        let q19 := Q 510000000
        have q21 := fun (q18 : Tropic.Good q6 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q19 true q18)
        have q22 := Tropic.Step.cmp_link q6 q3 q19 q7 (@And.right _ _ (@QS_cmp _)) q21
        have q23 := Tropic.Step.cmp_link _ (Tropic.Step.two q6) _ _ q17 q22
        have q26 := fun (q24 : ¬Tropic.Cmp q6 q3 q7 (Scale.R.val m)) => @Iff.mp _ (¬¬Grow q3 1 (Scale.R.val m)) (Iff.refl (¬Scale.Tiny ledgerD (Scale.R.val m))) (@Surf.big _ _ _ _ _ qi1 _ _ _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q24)
        have q27 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q22
        have q28 := Tropic.Step.prod_nz q6 (Scale.R.val c) (Scale.R.val m) (Scale.R.val c * Scale.R.val m) rfl q23 q27
        have q29 := Tropic.Mag.ofUnit _ _ q3 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofMul q6 _ _ _ q12 _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 0 _ 11 rfl rfl) rfl q28))
        have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q3 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl))) _ q29
        have q31 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val c * Scale.R.val m) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.R.val c) (Tropic.fork q6 3 (fun h => Scale.R.val m)
          fun h => Tropic.Op.sub q6 q7 (Scale.R.val c))) }) 1 q7 11 rfl rfl
        have q32 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val c * Scale.R.val m) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.R.val c) (Tropic.fork q6 3 (fun h => Scale.R.val m)
          fun h => Tropic.Op.sub q6 q7 (Scale.R.val c))) }) 3 (Scale.R.val m) 11 rfl rfl
        have q33 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q32 (Classical.byContradiction q26) q22 (Tropic.Mag.rootMark q6 q3)
        have q34 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q6) _ _ q31 _ _ q12 q17 q22 (Tropic.Mag.twoMark q6 q3)
        have q35 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34)
        have q37 := fun (q1 : ¬¬Scale.Tiny ledgerD (Scale.R.val (c * m))) => have q4 := (fun (q2 : ¬¬Grow q3 1 (Scale.R.val (c * m))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q8 := (@Iff.mp _ (¬Tropic.Cmp q6 q3 q7
          (Scale.R.val c * Scale.R.val m)) (@Iff.refl _) (Classical.byContradiction q4) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q8 q28 _ q35
          (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :)
        exact Classical.byContradiction q37),ly,?_,fun _ _ _ b => congrArg F (h.reads _ _ _ b),
    ?_,?_,fun S g a b => dist S S _ (h.gate S g a b),fun S p => dist _ _ _ (h.perm S p)⟩
  · obtain ⟨a,ma,na,u⟩ := h.bounded
    obtain ⟨b,mb,nb,d⟩ := k.bound a ma na
    exact ⟨b,mb,nb,fun _ _ => d _ (u ..)⟩
  · intro S
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
     have q3 := @instHFiniteProdObj _ _ q2 (instHFiniteHFin extent)
     have q4 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
     have q5 := @instHFiniteOfTestable _ (@instTestableOfAir _ q4)
     have q6 := @instHFiniteArr _ _ q5 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have q7 := @instHFiniteArr _ _ q3 q6
     have q8 := @tape_nonempty A Reed
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
     let q10 : (Scale.R G) := 1 / 1000000
     let q11 := Scale.R.val (ex (Y S) (Y ∅) q10 / (c * m))
     let q12 := q11 ^ 2
     let q13 : (NSA.Obj.El (fixed ℝ)) := (hnatCast (HFinset.card S) + 1) ^ 3
     have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q16 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q15 }
     let q17 := Scale.R.val (ex (X S) (X ∅) q10 / m)
     let q18 := q17 ^ 2
     have q20 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
     have q21 := @Scale.instSmallProdObj _ _ _ q20 instSmallRootSheet
     have q22 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
     have q23 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q22)
     have q24 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q21 q23)
     have q27 := fun (q25 : Probe) => have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) S q25 :); (Plot.app (ly q25) q26 :)
     have q30 := fun (q28 : Probe) => have q29 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q28 :); (Plot.app (ly q28) q29 :)
     have q31 := compare (@ex_nn _ _ _ _ _ q24 q8 _ _ q10 q27 q30) (tail S q10)
     have q32 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 q11 q17)) (Tropic.Op.leSub q16 q11 q17) (And.right q31)
     have q33 := Tropic.spot_intro q16 ({ base := 15, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q12) fun h => q11)) (Tropic.fork q16 3 (fun h => q17) (Tropic.fork q16 4 (fun h => q18) fun h =>
       Tropic.Op.sub q16 q11 q17)) }) 5 (Tropic.Op.sub q16 q11 q17) 15 rfl rfl
     have q49 := Tropic.spot_intro q16 ({ base := 15, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q12) fun h => q11)) (Tropic.fork q16 3 (fun h => q17) (Tropic.fork q16 4 (fun h => q18) fun h =>
       Tropic.Op.sub q16 q11 q17)) }) 3 q17 15 rfl rfl
     have q50 := Tropic.spot_intro q16 ({ base := 15, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q12) fun h => q11)) (Tropic.fork q16 3 (fun h => q17) (Tropic.fork q16 4 (fun h => q18) fun h =>
       Tropic.Op.sub q16 q11 q17)) }) 4 q18 15 rfl rfl
     have q55 := Tropic.spot_intro q16 ({ base := 15, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q12) fun h => q11)) (Tropic.fork q16 3 (fun h => q17) (Tropic.fork q16 4 (fun h => q18) fun h =>
       Tropic.Op.sub q16 q11 q17)) }) 0 q13 15 rfl rfl
     have q56 := Tropic.spot_intro q16 ({ base := 15, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q12) fun h => q11)) (Tropic.fork q16 3 (fun h => q17) (Tropic.fork q16 4 (fun h => q18) fun h =>
       Tropic.Op.sub q16 q11 q17)) }) 1 q12 15 rfl rfl
     have q57 := Tropic.checked q16 ({ base := 15, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q12) fun h => q11)) (Tropic.fork q16 3 (fun h => q17) (Tropic.fork q16 4 (fun h => q18) fun h =>
       Tropic.Op.sub q16 q11 q17)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 15 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 2)))) 2)))) 15 rfl rfl
     have q59 := fun (q1 : ¬Grow (Scale.v pebble) q12 q13) => have q38 := (fun (q36 : Tropic.Good q16 true true q11) => Tropic.Step.cmp_z q16 (Scale.v pebble) q12 q13 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q16 q11 q12 1 rfl)
       (@Tropic.Step.sign_zero q16 q11 (@And.left _ _ q31) q36)) :); have q40 := (fun (q19 : ¬Tropic.Promo q16 true q11 q17) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
       (@Tropic.Lin.ofNotPromo q16 _ q11 _ q17 _ (@Tropic.spot_intro q16 _ 3 q17 15 rfl rfl) q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q33 q32) :); have q35 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q16 _ _ q11 _ (@Tropic.Lin.radd q16 _ _ _ (@Tropic.spot_intro q16 _ 5 _ 15 rfl rfl) q17 _ (@Tropic.spot_intro q16 _ 3 q17 15 rfl rfl) q11 _ (@Tropic.spot_intro q16 _ 2 q11 15 rfl rfl)
       (@Tropic.Op.subRow q16 q11 q17))) _ q34 :); (Tropic.Lin.finish q16 ({ base := 15, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q13) (Tropic.fork q16 1 (fun h => q12) fun h => q11)) (Tropic.fork q16 3 (fun h => q17)
       (Tropic.fork q16 4 (fun h => q18) fun h => Tropic.Op.sub q16 q11 q17)) }) true q11 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q16 _ 2 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))))) q35 0 (@Tropic.checked q16 _ _ 15 rfl rfl) q38 :) :); have q41 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40) :); have q44 := (fun (q42 : Tropic.Good q16 false false q11) => Tropic.Step.cmp_z q16
       (Scale.v pebble) q12 q13 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q16 q11 q12 1 rfl) q42) :); have q46 := (fun (q14 : Tropic.Good q16 false false q18) => Tropic.Step.cmp_link _ (Tropic.Step.two q16) _ _ q41 q44 (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q16 q17 q18 1 rfl) q14) :); have q47 := (Tropic.Step.cmp_link q16 (Scale.v pebble) q18 q13 (@Surf.escape _ _ _ _ _ qi1 _ _ _ _ h S) q46 :); have q48 := (Tropic.Step.cmp_link _
       (Tropic.Step.two q16) _ _ q41 q44 :); have q51 := (Tropic.Mag.ofPow _ _ _ _ q49 _ _ q50 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18) q48 :); have q52 := (Tropic.Mag.ofUnit _ _ (Scale.v pebble) _ (Tropic.Mag.negUnit _ _ _ q51) :);
       have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 _ _ _ (@Tropic.Mag.ofPow q16 _ q11 _ (@Tropic.spot_intro q16 _ 2 q11 15 rfl rfl) q12 _ (@Tropic.spot_intro q16 _ 1 q12 15 rfl rfl) 2 rfl q44)) _ q52 :);
       have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q16 _ _ _ q18 _ q50 q13 _ (@Tropic.spot_intro q16 _ 0 q13 15 rfl rfl) (@Surf.escape _ _ _ _ _ qi1 _ _ _ _ h S) q46 (@Tropic.Mag.rootMark q16 _)) _ (@Tropic.Mag.times q16 _ _ _
       (@Tropic.Mag.weak q16 _ _ _ q11 _ (@Tropic.spot_intro q16 _ 2 q11 15 rfl rfl) q17 _ q49 q41 q44 (@Tropic.Mag.twoMark q16 _)) 2) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ q55 _ _ q56 q1 q47 _
       (Tropic.Mag.plus _ _ _ _ q53 _ q54) q57 :); (Tropic.Mag.finish _ _ q58 :)
     exact Classical.byContradiction q59)
  · intro S i j a
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
     have q3 := @instHFiniteProdObj _ _ q2 (instHFiniteHFin extent)
     have q4 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
     have q5 := @instHFiniteOfTestable _ (@instTestableOfAir _ q4)
     have q6 := @instHFiniteArr _ _ q5 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have q7 := @instHFiniteArr _ _ q3 q6
     have q8 := @tape_nonempty A Reed
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q10 := Scale.res G (Q (i + 2)) / 2
     let q11 := ex (Y S) (Y ∅) q10
     have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q14 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q13 }
     let q15 := Scale.R.val (q11 / (c * m))
     let q16 := Scale.R.val (ex (X S) (X ∅) q10 / m)
     have q17 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
     have q18 := @Scale.instSmallProdObj _ _ _ q17 instSmallRootSheet
     have q19 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
     have q20 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q19)
     have q21 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q18 q20)
     have q24 := fun (q22 : Probe) => have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) S q22 :); (Plot.app (ly q22) q23 :)
     have q27 := fun (q25 : Probe) => have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ q25 :); (Plot.app (ly q25) q26 :)
     have q28 := compare (@ex_nn _ _ _ _ _ q21 q8 _ _ q10 q24 q27) (tail S q10)
     have q29 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 q15 q16)) (Tropic.Op.leSub q14 q15 q16) (And.right q28)
     let q30 := Tropic.Step.one q14
     have q31 := Tropic.spot_intro q14 ({ base := 7, env := Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q16) fun h => q30) (Tropic.fork q14 2 (fun h => q15) fun h => Tropic.Op.sub q14 q15 q16) }) 3 (Tropic.Op.sub q14 q15 q16) 7 rfl rfl
     have q39 := fun (q37 : Tropic.Good q14 false false (Q i)) => @Iff.mp (0 < Q i) (¬Tropic.Good q14 true true (Q i)) (Tropic.Op.ltNot q14 (Tropic.Step.zero q14) (Q i)) (And.left (Q_large i)) (Tropic.Step.of_zero q14 (Q i) true q37)
     have q40 := Tropic.Step.cmp_link q14 (Scale.v (QS i)) (Q i) q30 (@And.right _ _ (@QS_cmp i)) q39
     have q49 := Tropic.spot_intro q14 ({ base := 7, env := Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q16) fun h => q30) (Tropic.fork q14 2 (fun h => q15) fun h => Tropic.Op.sub q14 q15 q16) }) 0 q16 7 rfl rfl
     have q50 := Tropic.spot_intro q14 ({ base := 7, env := Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q16) fun h => q30) (Tropic.fork q14 2 (fun h => q15) fun h => Tropic.Op.sub q14 q15 q16) }) 1 q30 7 rfl rfl
     have q51 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v (QS i)) q30 q16) (@Iff.refl _) (@Surf.tail _ _ _ _ _ qi1 _ _ _ _ h _ _ j a)
     have q53 := Tropic.checked q14 ({ base := 7, env := Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q16) fun h => q30) (Tropic.fork q14 2 (fun h => q15) fun h => Tropic.Op.sub q14 q15 q16) }) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
     have q55 := fun (q1 : ¬Small (QS i) (c * m) q11) => have q36 := (fun (q35 : ¬Tropic.Cmp q14 (Scale.v (QS i)) q30 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q43 := (fun (q34 : Tropic.Good q14 true true q15) =>
       have q41 := (Tropic.Step.sign_zero q14 q15 (@And.left _ _ q28) q34 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q40 q41 :) :); have q45 := (fun (q12 : ¬Tropic.Promo q14 true q15 q16) =>
       have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (@Tropic.Lin.ofNotPromo q14 _ q15 _ q16 _ (@Tropic.spot_intro q14 _ 0 q16 7 rfl rfl) q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
       (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q31 q29) :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 _ _ q15 _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 3 _ 7 rfl rfl) q16 _
       (@Tropic.spot_intro q14 _ 0 q16 7 rfl rfl) q15 _ (@Tropic.spot_intro q14 _ 2 q15 7 rfl rfl) (@Tropic.Op.subRow q14 q15 q16))) _ q32 :); (Tropic.Lin.finish q14
       ({ base := 7, env := Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q16) fun h => q30) (Tropic.fork q14 2 (fun h => q15) fun h => Tropic.Op.sub q14 q15 q16) }) true q15 true (Tropic.Pack.spot (Nat.pow 7 2))
       (@Tropic.spot_intro q14 _ 2 q15 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q33 0 (@Tropic.checked q14 _ _ 7 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q45) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q40 :); have q48 := (Tropic.Step.cmp_link _ (Tropic.Step.two q14) _ _ q46 q47 :); have q52 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q14 _ _ _ q30 _ q50 q15 _ (@Tropic.spot_intro q14 _ 2 q15 7 rfl rfl) (Classical.byContradiction q36) q40 (@Tropic.Mag.rootMark q14 _)) _ (@Tropic.Mag.weak q14 _ _ _ q15 _
       (@Tropic.spot_intro q14 _ 2 q15 7 rfl rfl) q16 _ q49 q46 q47 (@Tropic.Mag.twoMark q14 _)) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q50 q51 q48 _ q52 q53 :); (Tropic.Mag.finish _ _ q54 :)
     exact Classical.byContradiction q55)
