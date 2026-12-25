-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Paint
public import OAI.NumberTheory.EllipticRank.SAM.Lead
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Flag

variable {A : NSA.Obj.{0}} {s : Screen A V}

/-- In the common apartment, write P move, M return, Z next test P+W.
A pairing against step W after return is bounded below by
the forward pairing difference before return, up to a squared-norm fee. -/
theorem slope_bound {P M Z W : V.Flag} {p z w : A → ℝˢ}
    (pp : s.Paint p P) (pm : s.Paint (fun a => -p a) M)
    (pz : s.Paint z Z) (pw : s.Paint w W)
    (e : ∀ a, z a = p a + w a) (F : V.Flag) :
    F.pair Z - F.pair P - F.norm^2/2 ≤ (ringBack P M F).pair W := by
  let Y := ringBack P M F
  have i : F.pair Z ≤ Y.pair Z := pp.improves pm (by simp) pz _
  have b : - F.pair P - (F.norm^2 - Y.norm^2)/2 ≤ Y.pair M :=
    (pp.axis pm (by simp)).rebate F
  rw [←(pz.add pm).eq pw (fun a => by rw [e]; ring)]
  apply le_trans _ (pair_add Y _ _)
  linarith only [i,b,sq_nonneg Y.norm]

/-- Choose a random interior measurement along a long segment in the
step direction. On average its axial return has controlled width
in that direction. -/
theorem bend (F : V.Flag) {n : ℕˢ} [G.Small (HFin n)] [Nonempty (HFin n)]
    (z : ℕˢ → A → ℝˢ)
    (P M : ℕˢ → V.Flag)
    (lP : Legal P) (lM : Legal M)
    (pp : ∀ i, i ≤ n+1 → s.Paint (z i) (P i))
    (pm : ∀ i, i ≤ n+1 → s.Paint (fun a => -z i a) (M i))
    {w : A → ℝˢ} {U D : V.Flag}
    (pu : s.Paint w U) (pd : s.Paint (fun a => -w a) D)
    (step : ∀ i, i ≤ n → ∀ a, z (i+1) a = z i a + w a) :
    ravg (fun i : HFin n => width U D
      (ringBack (P (hval i+1)) (M (hval i+1)) F)) ≤
    F.norm^2 + width U D F / G.res n := by
  let q i := F.pair (P i) - F.pair (P (i+1))
  have d : q n - q 0 ≤ width U D F := by
    have t := pair_add F (P n) U
    have b := pair_add F (P (0+1)) D
    rw [((pp _ (by (suffices qqq0 : ∀ {x27 : ℕ}, @LE.le ℕ _ x27 (@HAdd.hAdd ℕ ℕ ℕ _ x27 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       have qq13 := fun (qq1 : ShelfModel.Stage) => have qq11 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 n qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2
                         (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq4 (@Transfer.tr_std qq1 ℕ 1) :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _
                         (@instAddHy._proof_1 ℕ instAddNat n 1) _ qq5 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => qq2 i + 1) qq4 qq6 :); have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                         ρ.1.2 ≤ ρ.2) _ _ qq7 :); have qq10 := (Transfer.finish _ _ qq8 (fun (qq9 : ShelfModel.Sample) => @qqq0 (qq2 qq9)) :); (Transfer.doneBase qq1 _ qq10 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq11 :)
                       exact Transfer.doneClose _ _ qq13); rename_i qqc1 qqc0; clear n qqc1 qqc0 pp pm step t; intro n); omega)).add pu).eq (pp (n+1) le_rfl)
      (fun a => (step _ le_rfl a).symm)] at t
    rw [((pp _ (by (suffices qqq0 : ∀ {x27 : ℕ}, @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@HAdd.hAdd ℕ ℕ ℕ _ x27 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from
                      (by
                       set_option backward.isDefEq.respectTransparency false in
                       have qq16 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat 0 1) _ (@Transfer.Prog.models_push qq1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push qq1
                         (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℕ _)) (@Transfer.tr_std qq1 ℕ _)) :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (0 + 1) _ (fun i => 0 + 1)
                         (@Transfer.Prog.models_empty qq1) qq4 :); have qq14 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 n qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2
                         (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq6 (@Transfer.tr_std qq1 ℕ 1) :); have qq8 := (Transfer.Prog.rep_read _ _ _ _ _
                         (@instAddHy._proof_1 ℕ instAddNat n 1) _ qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => qq2 i + 1) qq5 qq8 :); have qq10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                         ρ.1.2 ≤ ρ.2) _ _ qq9 :); have qq12 := (fun (qq11 : ShelfModel.Sample) => @qqq0 (qq2 qq11) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq10 qq12) :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq14 :)
                       exact Transfer.doneClose _ _ qq16); rename_i qqc1 qqc0; clear n qqc1 qqc0 pp pm step t; intro n); omega)).add pd).eq (
                                                    pp 0 (by (suffices qqq0 : ∀ {x27 : ℕ}, @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (@HAdd.hAdd ℕ ℕ ℕ _ x27 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 have qq15 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1)
                                                                   (@Transfer.tr_std qq1 ℕ 0) :); have qq13 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 n qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                   (fixed ℕ) _ n _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq5
                                                                   (@Transfer.tr_std qq1 ℕ 1) :); have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ qq6 :); have qq8 := (Transfer.Prog.models_push _
                                                                   (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => qq2 i + 1) qq4 qq7 :); have qq9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq8 :); have qq11 := (fun
                                                                   (qq10 : ShelfModel.Sample) => @qqq0 (qq2 qq10) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq9 qq11) :) :);
                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq13 :)
                                                                 exact Transfer.doneClose _ _ qq15); rename_i qqc1 qqc0; clear n qqc1 qqc0 pp pm step t; intro n); omega))
      (fun a => by rw [step _ (by (suffices qqq0 : ∀ {x28 : ℕ}, @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x28 from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have qq11 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℕ 0) :);
                                        have qq9 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 n qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2 qq4 qq3 :);
                                        have qq6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq5 :); have qq8 := (Transfer.finish _ _ qq6 (fun (qq7 : ShelfModel.Sample) => @qqq0 (qq2 qq7)) :);
                                        (Transfer.doneBase qq1 _ qq8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq9 :)
                                      exact Transfer.doneClose _ _ qq11); rename_i qqc1 qqc0; clear n qqc1 qqc0 pp pm step t; intro n); omega)]; ring)] at b
    unfold q width
    linarith only [t,b]

  have lq : Legal q := by unfold q; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Plot.app (legal_pair J) (legal_auto V J)) (legal_auto F J)) (Plot.app (lP J) ‹Plot x›))) (Plot.app
    (Plot.app (Plot.app (legal_pair J) (legal_auto V J)) (legal_auto F J)) (Plot.app (lP J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
    (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto 1 J)))))
  have pos := G.small_card_pos (HFin n)
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [←sum_eq_mul_ravg (h := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_width J) (legal_auto V J)) (legal_auto U J)) (legal_auto D J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ringBack J)
    (legal_auto V J)) (Plot.app (lP J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (legal_auto 1 J))))) (Plot.app (lM J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (legal_auto 1 J))))) (legal_auto F J))) _,mul_add]
  have e : G.res n = G.res (hcard (HFin n)) := by simp
  rw [e, mul_div_cancel₀ _ pos.ne']
  apply le_trans _ (add_le_add le_rfl d)
  rw [←lq.sum_step n,←Scale.sum_const]
  (suffices qqq0 : ∀ (i : NSA.Obj.El (HFin n)), width U D (ringBack (P (hval i + 1)) (M (hval i + 1)) F) ≤ Flag.norm F ^ 2 + (q (hval i + 1) - q (hval i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1 _
      have qq14 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      have qq23 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (HFin n)) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V qq1 :); have qq5 := (@legal_auto _ _ _
        (@Flag.instAllLegal G kx C V) U qq1 :); have qq6 := (Plot.app (Plot.app (@legal_width G kx C qq1) qq4) qq5 :); have qq7 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) D qq1 :); have qq10 := (fun (qq8 : NSA.Obj.El qq1.obj) =>
        @instAddHy._proof_1 ℕ instAddNat (hval (qq2 qq8)) 1 :); have qq11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty qq1 :); have qq13 := (fun (qq12 : NSA.Obj.El qq1.obj) => @hval._proof_1 n
        (qq2 qq12) :); have qq15 := (@legal_auto _ _ _ qq14 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) qq1 :); have qq16 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) qq15 qq3 :);
        have qq17 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (qq2 i)) qq11 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq13 qq16) :); have qq18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 qq1 :);
        have qq19 := (@Transfer.Prog.plot_read _ _ _ _ _ _ qq10 (Transfer.Prog.plot_push _ (fun ρ => ℕ) qq17 qq18) :); have qq20 := (Plot.app (Plot.app (@legal_ringBack G kx C qq1) qq4) (Plot.app (lP qq1) qq19) :);
        have qq21 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F qq1 :); have qq22 := (Plot.app (Plot.app qq20 (Plot.app (lM qq1) qq19)) qq21 :); (Plot.app (Plot.app qq6 qq7) qq22 :)
      let qq24 := Space.witness (internalSpace Dyn)
      have qq25 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) qq24 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => width U D (ringBack (P (hval i + 1)) (M
        (hval i + 1)) F)) qq23
      have qq26 := @Scale.small_hFinite _ _ qqi1
      let qq27 := HMeasure.count (HFinset.univ (HFin n))
      have qq28 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qqi1)
      have qq29 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq28
      have qq30 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qqi1)
      have qq31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval qq27) (fun i => width U D (ringBack (P (hval i + 1)) (M (hval i + 1)) F)) qq25
      have qq36 := fun (qq32 : Probe) (qq33 : NSA.Obj.El qq32.obj → NSA.Obj.El (HFin n)) (qq34 : Plot qq33) => @legal_auto _ _ _ (Scale.instAllLegalR G) (Flag.norm F ^ 2 :) qq32
      have qq37 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) qq24 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) ((fun i => Flag.norm F ^ 2 : (NSA.Obj.El
        (HFin n) → Scale.R G)) :) qq36
      have qq38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval qq27) ((fun i => Flag.norm F ^ 2 : (NSA.Obj.El (HFin n) → Scale.R G)) :) qq37
      have qq55 := fun (qq39 : Probe) (qq40 : NSA.Obj.El qq39.obj → NSA.Obj.El (HFin n)) (qq41 : Plot qq40) => have qq44 := (fun (qq42 : NSA.Obj.El qq39.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (qq40 qq42)) 1 :);
        have qq45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty qq39 :); have qq47 := (fun (qq46 : NSA.Obj.El qq39.obj) => @hval._proof_1 n (qq40 qq46) :); have qq48 := (@legal_auto _ _ _ qq14
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) qq39 :); have qq49 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) qq48 qq41 :); have qq50 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval
        (qq40 i)) qq45 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq47 qq49) :); have qq51 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 qq39 :); have qq52 := (@Transfer.Prog.plot_read _ _ _ _ _ _ qq44 (Transfer.Prog.plot_push _
        (fun ρ => ℕ) qq50 qq51) :); have qq53 := (Plot.app (@Scale.legal_sub G qq39) (Plot.app (lq qq39) qq52) :); have qq54 := (@Plot.app _ _ _ _ _ _ _ _ (lq qq39) (fun i => hval (qq40 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ qq47 qq49) :); (Plot.app qq53 qq54 :)
      have qq56 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) qq24 (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => q (hval i + 1) - q (hval i)) qq55
      have qq57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval qq27) (fun i => q (hval i + 1) - q (hval i)) qq56
      have qq58 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
      have qq59 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq29 qq30 _ qq58
      have qq60 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ qq31 (Sums.add _ qq38 qq57) True.intro qqq0)); intro i
  have hi : hval i + 1 ≤ n+1 := by (suffices qqq0 : ∀ {x30 : ℕ}, ∀ (x31 : Fin x30), @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x31.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@HAdd.hAdd ℕ ℕ ℕ _ x30 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from
                                      (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have qq26 := fun (qq1 : ShelfModel.Stage) => have qq24 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 n qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2
                                         (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq23 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → Fin (qq2
                                         (qq6.run i))) (qq8 : NSA.Rep qq6.stage i qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage)
                                         (Rep.reidx qq3 qq6) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ qq7 qq9 qq8 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ qq10 :);
                                         have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq7 i).val) (@Transfer.Prog.models_empty qq6.stage) qq11 :); have qq13 := (Transfer.Prog.models_push _
                                         (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq12 (@Transfer.tr_std qq6.stage ℕ 1) :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ qq13 :);
                                         have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (qq7 i).val + 1) (@Transfer.Prog.models_empty qq6.stage) qq14 :); have qq16 := (Transfer.Prog.models_push _
                                         (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq9 (@Transfer.tr_std qq6.stage ℕ 1) :); have qq17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ qq16 :);
                                         have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => qq2 (qq6.run i) + 1) qq15 qq17 :); have qq19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq18 :);
                                         have qq21 := (fun (qq20 : ShelfModel.Sample) => @qqq0 (qq2 (qq6.run qq20)) (qq7 qq20) :); (Transfer.doneBase qq6.stage _ (Transfer.finish _ _ qq19 qq21) :) :); (Transfer.discharge _ _
                                         (HFin n) _ _ qq5 qq23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq24 :)
                                       exact Transfer.doneClose _ _ qq26); rename_i qqc1 qqc0; clear n qqc1 qqc0 pp pm step d pos e i; intro n i); omega
  have b := slope_bound (pp _ hi) (pm _ hi) (pp _ (by (suffices qqq0 : ∀ {x31 : ℕ}, ∀ (x32 : Fin x31), @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x32.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ
                                                         (nat_lit 1) One.toOfNat1)) (@HAdd.hAdd ℕ ℕ ℕ _ x31 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have qq29 := fun (qq1 : ShelfModel.Stage) => have qq27 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 n qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                            (fixed ℕ) _ n _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq26 := (fun (qq6 : Reidx qq1)
                                                            (qq7 : (i : ShelfModel.Sample) → Fin (qq2 (qq6.run i))) (qq8 : NSA.Rep qq6.stage i qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq2
                                                            (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ qq7 qq9 qq8 :);
                                                            have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ qq10 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq7 i).val)
                                                            (@Transfer.Prog.models_empty qq6.stage) qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq12 (@Transfer.tr_std qq6.stage ℕ 1) :);
                                                            have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                            (hval i + 1) _ (fun i => (qq7 i).val + 1) (@Transfer.Prog.models_empty qq6.stage) qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq15
                                                            (@Transfer.tr_std qq6.stage ℕ 1) :); have qq17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i + 1) 1) _ qq16 :);
                                                            have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1 + 1) _ (fun i => (qq7 i).val + 1 + 1) (@Transfer.Prog.models_empty qq6.stage) qq17 :);
                                                            have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq9 (@Transfer.tr_std qq6.stage ℕ 1) :); have qq20 := (Transfer.Prog.rep_read _ _ _ _ _
                                                            (@instAddHy._proof_1 ℕ instAddNat n 1) _ qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => qq2 (qq6.run i) + 1) qq18 qq20 :);
                                                            have qq22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq21 :); have qq24 := (fun (qq23 : ShelfModel.Sample) => @qqq0 (qq2 (qq6.run qq23)) (qq7 qq23) :);
                                                            (Transfer.doneBase qq6.stage _ (Transfer.finish _ _ qq22 qq24) :) :); (Transfer.discharge _ _ (HFin n) _ _ qq5 qq26 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq27 :)
                                                          exact Transfer.doneClose _ _ qq29); rename_i qqc1 qqc0; clear n qqc1 qqc0 pp pm step d pos e i hi; intro n i); omega)) pu
    (step _ (by (suffices qqq0 : ∀ {x31 : ℕ}, ∀ (x32 : Fin x31), @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x32.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x31 from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have qq24 := fun (qq1 : ShelfModel.Stage) => have qq22 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 n qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2
                      (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq21 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → Fin (qq2 (qq6.run i)))
                      (qq8 : NSA.Rep qq6.stage i qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :);
                      have qq10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ qq7 qq9 qq8 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ qq10 :); have qq12 := (Transfer.Prog.models_push _
                      (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq7 i).val) (@Transfer.Prog.models_empty qq6.stage) qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq12
                      (@Transfer.tr_std qq6.stage ℕ 1) :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                      (hval i + 1) _ (fun i => (qq7 i).val + 1) (@Transfer.Prog.models_empty qq6.stage) qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq2 (qq6.run i)) qq15 (Rep.reidx qq3 qq6) :);
                      have qq17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq16 :); have qq19 := (fun (qq18 : ShelfModel.Sample) => @qqq0 (qq2 (qq6.run qq18)) (qq7 qq18) :); (Transfer.doneBase qq6.stage _
                      (Transfer.finish _ _ qq17 qq19) :) :); (Transfer.discharge _ _ (HFin n) _ _ qq5 qq21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq22 :)
                    exact Transfer.doneClose _ _ qq24); rename_i qqc1 qqc0; clear n qqc1 qqc0 pp pm step d pos e i hi; intro n i); omega)) F
  have c := slope_bound (pp _ hi) (pm _ hi) (pp (hval i) (by (suffices qqq0 : ∀ {x32 : ℕ}, ∀ (x33 : Fin x32), @LE.le ℕ _ x33.val (@HAdd.hAdd ℕ ℕ ℕ _ x32 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 have qq23 := fun (qq1 : ShelfModel.Stage) => have qq21 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 n qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                   (fixed ℕ) _ n _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq20 := (fun (qq6 : Reidx qq1)
                                                                   (qq7 : (i : ShelfModel.Sample) → Fin (qq2 (qq6.run i))) (qq8 : NSA.Rep qq6.stage i qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
                                                                   qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ qq7 qq9 qq8 :);
                                                                   have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ qq10 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i =>
                                                                   (qq7 i).val) (@Transfer.Prog.models_empty qq6.stage) qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq9
                                                                   (@Transfer.tr_std qq6.stage ℕ 1) :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ qq13 :);
                                                                   have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => qq2 (qq6.run i) + 1) qq12 qq14 :); have qq16 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                   ρ.1.2 ≤ ρ.2) _ _ qq15 :); have qq18 := (fun (qq17 : ShelfModel.Sample) => @qqq0 (qq2 (qq6.run qq17)) (qq7 qq17) :); (Transfer.doneBase qq6.stage _
                                                                   (Transfer.finish _ _ qq16 qq18) :) :); (Transfer.discharge _ _ (HFin n) _ _ qq5 qq20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq21 :)
                                                                 exact Transfer.doneClose _ _ qq23); rename_i qqc1 qqc0; clear n qqc1 qqc0 pp pm step d pos e i hi b; intro n i); omega)) pd
    (fun a => by rw [step _ (by (suffices qqq0 : ∀ {n : ℕ} (i : Fin n), i.val ≤ n from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have qq21 := fun (qq1 : ShelfModel.Stage) => have qq19 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 n qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2
                                      (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq18 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → Fin (qq2
                                      (qq6.run i))) (qq8 : NSA.Rep qq6.stage i qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage)
                                      (Rep.reidx qq3 qq6) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ qq7 qq9 qq8 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ qq10 :);
                                      have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq7 i).val) (@Transfer.Prog.models_empty qq6.stage) qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ℕ) (fixed ℕ) _ n _ (fun i => qq2 (qq6.run i)) qq12 (Rep.reidx qq3 qq6) :); have qq14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq13 :); have qq16 := (fun (qq15 : ShelfModel.Sample) =>
                                      @qqq0 (qq2 (qq6.run qq15)) (qq7 qq15) :); (Transfer.doneBase qq6.stage _ (Transfer.finish _ _ qq14 qq16) :) :); (Transfer.discharge _ _ (HFin n) _ _ qq5 qq18 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq19 :)
                                    exact Transfer.doneClose _ _ qq21); rename_i qqc1 qqc0; clear n qqc1 qqc0 pp pm step d pos e i hi b; intro n i); omega)]; ring) F
  unfold q width
  linarith only [b,c]

theorem width_scale {u : ℝˢ} (p : 0 ≤ u) (m : G.Mod u) (P M X : V.Flag) :
    width (P.scale u m) (M.scale u m) X = G.res u * width P M X := by
  unfold width
  rw [pair_comm X,pair_comm X,scale_pair,scale_pair,pair_comm P,pair_comm M,
    max_eq_left (by (set_option backward.isDefEq.respectTransparency false in
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Scale.R.val (Scale.res G u)
                     let q6 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5
                     let q7 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => u - q5) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4
                       (fun h => u) fun h => Tropic.Step.zero q4)) }
                     have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 0 (u - q5) 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 4 u 9 rfl rfl) (Tropic.Op.subRow q4 u q5)
                     have q9 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q7 4 u 9 rfl rfl) p
                     let q21 := Tropic.Step.two q4
                     have q22 := Tropic.spot_intro q4 q7 1 (Tropic.Step.one q4) 9 rfl rfl
                     have q24 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5))
                     have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (u - q5)) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G u) m)
                     have q36 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _
                       (@Tropic.spot_intro q4 q7 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                     have q37 := Tropic.spot_intro q4 q7 5 (Tropic.Step.zero q4) 9 rfl rfl
                     have q45 := Tropic.checked q4 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                     have q47 := fun (q1 : ¬0 ≤ Scale.res G u) => have q14 := (fun (q13 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q13) :); have q16 := (fun (q2 : ¬Tropic.Promo q4 true q5 (u - q5)) =>
                       have q10 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q7 0 (u - q5) 9 rfl rfl) q2 :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q9 (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 9 0))) q10 :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q8) _ q11 :); (Tropic.Lin.finish q4 q7 true q5 false (Tropic.Pack.spot (Nat.pow 9 3))
                       (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q12 0 (@Tropic.checked q4 q7 _ 9 rfl rfl) q14 :) :); have q17 := (Tropic.Step.promo_cmp _ _ _ _
                       (Classical.byContradiction q16) :); have q20 := (fun (q18 : Tropic.Good q4 false false q5) => have q19 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Scale.res G u))
                       (Tropic.Step.of_zero q4 q5 false q18) :); (q1 q19 :) :); have q28 := (fun (q25 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5) => have q26 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _
                       (@Tropic.Op.eqZero q4 q5) q25) :); have q27 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Scale.res G u)) q26 :); (q1 q27 :) :); have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (Scale.res G u))
                       (Iff.mpr q24 q28) :); have q31 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q6) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q6) (@Iff.refl _) q29 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
                       have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q4 (Scale.v G)) :);
                       have q34 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 0 (u - q5) 9 rfl rfl) q17 q20 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                       have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q42 := (fun (q35 : ¬Tropic.Cmp q4 q21 q6 q5) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                       (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q6 true _ _ q37 rfl) (Tropic.Pack.spot
                       (Nat.pow 9 3)) q38 :); (Tropic.Lin.finish q4 q7 false q6 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot
                       (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q4 q7 _ 9 rfl rfl) q40 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) _ _
                       (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) (Classical.byContradiction q42) q40 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q44 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q34 _ q43) :);
                       have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q7 0 (u - q5) 9 rfl rfl) _ _ q22 q32 (Tropic.Step.cmp_link _ q21 _ _ q17 q20) _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
                     exact Classical.byContradiction q47))]
  ring

end OAI.NumberTheory.EllipticRank.SAM
