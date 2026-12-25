-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Supermodular

/-!
# Raw pairing
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Flag

/-- Trace restricted to a subspace. -/
def moment (X : V.Flag) (a : V.Sub) := X.lift fun b => (a ⊓ b).dim

/-- Joint product moment. -/
def pair (X Y : V.Flag) := X.lift Y.moment

theorem legal_moment : Legal (@moment G κ C) := by unfold moment; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (legal_lift J_2) (Plot.app
                                                     (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                     (legal_ieval_const r_1 J_2) (plot_id J_2)))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Sub.legal_dim J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›))
theorem legal_pair : Legal (@pair G κ C) := by unfold pair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (legal_lift J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                                                 (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                                                 (Plot.app (Plot.app (legal_moment J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)

variable (X Y Z T : V.Flag)

@[simp] theorem moment_bot : X.moment ⊥ = 0 := by unfold moment; (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (⊥ ⊓ X.cut t)) (@Sub.dim G κ C V (⊥ ⊓ cut 0 t))) 0 from
                                                                    (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     have q11 := fun (q1 : Probe) => have q9 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub V) (q5 : Plot q4) =>
                                                                       have q6 := (Plot.app (@Sub.legal_dim G κ C q2) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q2) :); have q7 := (Plot.app (@Sub.legal_inf G κ C q2) (@legal_auto _ _ _
                                                                       (@Obj.instAllLegal G κ C) V q2) :); have q8 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) ⊥ q2 :); (Plot.app q6 (Plot.app (Plot.app q7 q8) q5) :) :);
                                                                       (@plot_fun q1 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x =>
                                                                          Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim (⊥ ⊓ b)) q9 :)
                                                                     have q12 := @congrArg _ (Scale.R G → Prop) _ _ Eq (lift_layer X _ q11)
                                                                     have q15 := fun (q13 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q13 ((density X (fun b => Sub.dim (⊥ ⊓ b)) q11).val q13) (Piece.val 0 q13)) (q0 q13)
                                                                     exact Eq.mpr (id (congrFun' q12 0)) (Piece.Layer.left q15)); intro t); simp

@[simp] theorem moment_top : X.moment ⊤ = X.tr := by simp [moment,tr]

theorem pair_comm : X.pair Y = Y.pair X := by
  have e := lift_comm (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (legal_auto V J_1)) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) X Y (fun a b => (a ⊓ b).dim)
  refine e.trans ?_
  rw [pair]
  congr 1; funext b; simp only [moment,inf_comm _ b]

theorem moment_sort (a b) :
    X.moment a + Y.moment b ≤
      (X ⊓ Y).moment (a ⊓ b) + (X ⊔ Y).moment (a ⊔ b) := by
  unfold moment; (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.dim (a ⊓ X.cut t) - Sub.dim (a ⊓ cut 0 t) + (Sub.dim (b ⊓ Y.cut t) - Sub.dim (b ⊓ cut 0 t)) ≤ Sub.dim (a ⊓ b ⊓ (X ⊓ Y).cut t) - Sub.dim (a ⊓ b ⊓ cut 0 t) + (Sub.dim
                    ((a ⊔ b) ⊓ (X ⊔ Y).cut t) - Sub.dim ((a ⊔ b) ⊓ cut 0 t)) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q10 : (Space.{1}) := Space.witness (internalSpace Dyn)
                     have q12 := fun (q1 : Probe) => have q9 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub V) (q5 : Plot q4) => have q6 := (Plot.app (@Sub.legal_dim G κ C q2) (@legal_auto _ _ _
                       (@Obj.instAllLegal G κ C) V q2) :); have q7 := (Plot.app (@Sub.legal_inf G κ C q2) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q2) :); have q8 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) a q2 :); (Plot.app q6
                       (Plot.app (Plot.app q7 q8) q5) :) :); (@plot_fun q1 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace q10 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim
                                                                (a ⊓ b)) q9 :)
                     have q13 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (lift_layer X _ q12)
                     have q25 := fun (q14 : Probe) => have q23 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q14.obj)) (q17 : NSA.Obj.El q15.obj → Obj.Sub V) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _
                       (@Obj.instAllLegal G κ C) V q15 :); have q20 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) b q15 :); have q21 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q15) q19) q20 :); (Plot.app (Plot.app
                       (@Sub.legal_dim G κ C q15) q19) (Plot.app q21 q18) :) :); (@plot_fun q14 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace q10 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                                                    (fun i b_1 => Sub.dim (b ⊓ b_1)) q23 :)
                     have q26 := @Piece.integral_add G (density X (fun b => Sub.dim (a ⊓ b)) q12) (density Y (fun b_1 => Sub.dim (b ⊓ b_1)) q25)
                     have q27 := Eq.trans (congr q13 (lift_layer Y _ q25)) (Eq.symm q26)
                     have q39 := fun (q28 : Probe) => have q37 := (fun (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q28.obj)) (q31 : NSA.Obj.El q29.obj → Obj.Sub V) (q32 : Plot q31) => have q33 := (@legal_auto _ _ _
                       (@Obj.instAllLegal G κ C) V q29 :); have q34 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) (a ⊓ b) q29 :); have q35 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q29) q33) q34 :); (Plot.app (Plot.app
                       (@Sub.legal_dim G κ C q29) q33) (Plot.app q35 q32) :) :); (@plot_fun q28 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace q10 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                                                    (fun i b_1 => Sub.dim (a ⊓ b ⊓ b_1)) q37 :)
                     have q40 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (lift_layer (X ⊓ Y) _ q39)
                     have q52 := fun (q41 : Probe) => have q50 := (fun (q42 : Probe) (q43 : NSA.Obj.El (Arr q42.obj q41.obj)) (q44 : NSA.Obj.El q42.obj → Obj.Sub V) (q45 : Plot q44) => have q46 := (@legal_auto _ _ _
                       (@Obj.instAllLegal G κ C) V q42 :); have q47 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) (a ⊔ b) q42 :); have q48 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q42) q46) q47 :); (Plot.app (Plot.app
                       (@Sub.legal_dim G κ C q42) q46) (Plot.app q48 q45) :) :); (@plot_fun q41 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace q10 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                                                    (fun i b_1 => Sub.dim ((a ⊔ b) ⊓ b_1)) q50 :)
                     have q53 := @Piece.integral_add G (density (X ⊓ Y) (fun b_1 => Sub.dim (a ⊓ b ⊓ b_1)) q39) (density (X ⊔ Y) (fun b_1 => Sub.dim ((a ⊔ b) ⊓ b_1)) q52)
                     have q54 := Eq.trans (congr q40 (lift_layer (X ⊔ Y) _ q52)) (Eq.symm q53)
                     have q55 := congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q27) q54
                     have q58 := fun (q56 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal LE.le q56 ((density X (fun b => Sub.dim (a ⊓ b)) q12 + density Y (fun b_1 => Sub.dim (b ⊓ b_1)) q25).val q56) ((density (X ⊓ Y) (fun b_1 =>
                       Sub.dim (a ⊓ b ⊓ b_1)) q39 + density (X ⊔ Y) (fun b_1 => Sub.dim ((a ⊔ b) ⊓ b_1)) q52).val q56)) (q0 q56)
                     exact Eq.mpr (id q55) (Piece.Layer.both q58)); intro t)
  have k := dim_sort a (X.cut t) b (Y.cut t)
  rw [cut_inf,cut_sup,cut_zero]
  split
  · simp only [inf_top_eq]; linarith [Sub.dim_inf_add_sup a b]
  · simpa using k

theorem supermodular_moment : Supermodular X.moment :=
  fun a b => by simpa using moment_sort X X a b

theorem pair_superadd : X.pair Z + Y.pair Z ≤ (X + Y).pair Z :=
  Z.supermodular_moment.lift_add (l := by exact fun I => Plot.app (Plot.app (legal_moment I) (legal_auto V I)) (legal_auto Z I)) X Y

theorem pair_sort :
    X.pair Y + Z.pair T ≤ (X ⊓ Z).pair (Y ⊓ T) + (X ⊔ Z).pair (Y ⊔ T) := by
  unfold pair; (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), moment Y (X.cut t) - moment Y (cut 0 t) + (moment T (Z.cut t) - moment T (cut 0 t)) ≤ moment (Y ⊓ T) ((X ⊓ Z).cut t) - moment (Y ⊓ T) (cut 0 t) + (moment (Y ⊔ T)
                  ((X ⊔ Z).cut t) - moment (Y ⊔ T) (cut 0 t)) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q4 := fun (q1 : Probe) => have q2 := (Plot.app (@legal_moment G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); (Plot.app q2 (@legal_auto _ _ _ (@instAllLegal G κ C V) Y q1) :)
                   have q5 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (lift_layer X _ q4)
                   have q9 := fun (q6 : Probe) => have q7 := (Plot.app (@legal_moment G κ C q6) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q6) :); (Plot.app q7 (@legal_auto _ _ _ (@instAllLegal G κ C V) T q6) :)
                   have q10 := @Piece.integral_add G (density X (moment Y) q4) (density Z (moment T) q9)
                   have q11 := Eq.trans (congr q5 (lift_layer Z _ q9)) (Eq.symm q10)
                   have q16 := fun (q12 : Probe) => have q13 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q12 :); have q14 := (@legal_auto _ _ _ (@instAllLegal G κ C V) (Y ⊓ T) q12 :);
                     (Plot.app (Plot.app (@legal_moment G κ C q12) q13) q14 :)
                   have q17 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (lift_layer (X ⊓ Z) _ q16)
                   have q22 := fun (q18 : Probe) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q18 :); have q20 := (@legal_auto _ _ _ (@instAllLegal G κ C V) (Y ⊔ T) q18 :);
                     (Plot.app (Plot.app (@legal_moment G κ C q18) q19) q20 :)
                   have q23 := @Piece.integral_add G (density (X ⊓ Z) (moment (Y ⊓ T)) q16) (density (X ⊔ Z) (moment (Y ⊔ T)) q22)
                   have q24 := Eq.trans (congr q17 (lift_layer (X ⊔ Z) _ q22)) (Eq.symm q23)
                   have q25 := congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q11) q24
                   have q28 := fun (q26 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal LE.le q26 ((density X (moment Y) q4 + density Z (moment T) q9).val q26) ((density (X ⊓ Z) (moment (Y ⊓ T)) q16 + density (X ⊔ Z) (moment
                     (Y ⊔ T)) q22).val q26)) (q0 q26)
                   exact Eq.mpr (id q25) (Piece.Layer.both q28)); intro t)
  have k := moment_sort Y T (X.cut t) (Z.cut t)
  rw [cut_inf,cut_sup,cut_zero]
  split
  · simp only [moment_top]; linarith [tr_sort Y T]
  · simpa using k

@[simp] theorem pair_zero : X.pair 0 = 0 := by rw [pair_comm,pair,lift_zero]
@[simp] theorem zero_pair : (0 : V.Flag).pair X = 0 := lift_zero _

@[simp] theorem const_pair (a ma) : (V.const a ma).pair X = G.res a * X.tr := by
  rw [pair,lift_const (lh := by exact fun I => Plot.app (Plot.app (legal_moment I) (legal_auto V I)) (legal_auto X I)) ..]; simp
@[simp] theorem pair_const (a ma) : X.pair (V.const a ma) = G.res a * X.tr :=
  (pair_comm ..).trans (const_pair ..)

@[simp] theorem scale_pair (a ma) :
    (X.scale a ma).pair Y = max (G.res a) 0 * X.pair Y :=
  X.lift_scale (l := by exact fun I => Plot.app (Plot.app (legal_moment I) (legal_auto V I)) (legal_auto Y I)) _ a ma
@[simp] theorem shift_pair (a ma) : (X.shift a ma).pair Y = X.pair Y + G.res a * Y.tr := by
  rw [pair,X.lift_shift (l := by exact fun I => Plot.app (Plot.app (legal_moment I) (legal_auto V I)) (legal_auto Y I)) _ a ma,pair]; simp

theorem moment_mono_slope {X Y : V.Flag} (k : X ≤ Y) {u v : V.Sub} (e : u ≤ v) :
    X.moment v - X.moment u ≤ Y.moment v - Y.moment u := by
  have h := moment_sort X Y v u
  rw [inf_of_le_left k,sup_of_le_right k,inf_of_le_right e,sup_of_le_left e] at h
  linarith

@[simp] theorem moment_const (a ma) (u : V.Sub) :
    (V.const a ma).moment u = G.res a * u.dim := by
  rw [moment,lift_const (lh := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (legal_auto u J)) ‹Plot x›)) ..]; simp

variable {Z} {b : ℝˢ}

theorem box.moment_slope (hz : Z.box b) {u v : V.Sub} (e : u ≤ v)
    (mb : G.Mod b) :
    |Z.moment v - Z.moment u| ≤ G.res b * (v.dim - u.dim) := by
  obtain ⟨l,r⟩ := (within_iff _ _ _ mb.neg mb).mp hz
  have k := moment_mono_slope l e
  have j := moment_mono_slope r e
  simp only [moment_const,Scale.res_neg] at k j
  rw [abs_le]; constructor <;> linarith

theorem box.pair_sub_le (hz : Z.box b) (mb : G.Mod b) :
    X.pair Z - Y.pair Z ≤ G.res b * X.d₁ Y :=
  lift_sub_le (l := by exact fun I => Plot.app (Plot.app (legal_moment I) (legal_auto V I)) (legal_auto Z I)) X Y Z.moment _ (fun _ _ e => hz.moment_slope e mb)

theorem box.pair_lip (hz : Z.box b) (mb : G.Mod b) :
    |X.pair Z - Y.pair Z| ≤ G.res b * X.d₁ Y :=
  abs_sub_le_iff.mpr ⟨hz.pair_sub_le X Y mb, X.d₁_comm Y ▸ hz.pair_sub_le Y X mb⟩

end Flag

namespace Frame.Code

variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

theorem moment {a p} [DecidablePred p] (m : F.Marks a p) :
    X.moment a = Scale.sum (fun i => if p i then x.res i * F.mass i else 0) := by
  have lp : Legal p := m.legal
  refine (x.lift_eq (lh := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (legal_auto a J)) ‹Plot x›))
    (lw := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (lp J) ‹Plot x›) (Plot.app (legal_mass F J) ‹Plot x›) (legal_auto 0 J)) (fun b => (a ⊓ b).dim) (fun i => if p i then F.mass i else 0) ?_).trans ?_
  · intro b q _ n
    have lq : Legal q := n.legal
    rw [inf_bot_eq,Sub.dim_bot,sub_zero,(m.inf n).dim]
    (suffices qqq0 : ∀ (i : NSA.Obj.El F.index), (if p i ∧ q i then mass F i else 0) = if q i then if p i then mass F i else 0 else 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2
        let qq3 := F.index
        have qq7 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El qq3) (qq4 : Plot qq2) => have qq5 := (Plot.app (Plot.app (legal_and qq1) (Plot.app (lp qq1) qq4)) (Plot.app (lq qq1) qq4) :);
          (plot_ite qq5 (Plot.app (@legal_mass G κ C V F qq1) qq4) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 qq1) :)
        have qq8 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
          if p i ∧ q i then mass F i else 0) qq7
        have qq9 := @small G κ C V F
        have qq10 := @Scale.small_hFinite _ _ qq9
        let qq11 := @HFinset.univ qq3 qq10
        have qq12 := @testable_sub _ (HFinset.pred qq11) (@Scale.Small.testable _ _ qq9)
        have qq13 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq12
        have qq14 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qq9)
        have qq15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) Scale.sum (instSummatorRElReval (HMeasure.count qq11)) (fun i => if p i ∧ q i then mass F i else 0) qq8
        have qq21 := fun (qq16 : Probe) (qq17 : NSA.Obj.El qq16.obj → NSA.Obj.El qq3) (qq18 : Plot qq17) => have qq19 := (plot_ite (Plot.app (lp qq16) qq18) (Plot.app (@legal_mass G κ C V F qq16) qq18) (@legal_auto _ _ _
          (Scale.instAllLegalR G) 0 qq16) :); (plot_ite (Plot.app (lq qq16) qq18) qq19 (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 qq16) :)
        have qq22 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
          if q i then if p i then mass F i else 0 else 0) qq21
        have qq23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) Scale.sum (instSummatorRElReval (HMeasure.count qq11)) (fun i => if q i then if p i then mass F i else 0 else 0) qq22
        have qq24 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq13 qq14 _ (@instSupportCount qq3 qq11)
        have qq25 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ qq15 qq23 True.intro qqq0))
    intro i; by_cases h : q i <;> simp [h]
  · (suffices q0 : ∀ (i : NSA.Obj.El F.index), (res x i * if p i then mass F i else 0) = if p i then res x i * mass F i else 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q3 := F.index
        have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Scale.legal_mul G q1) (Plot.app (@legal_res G κ C V F X x q1) q4) :); have q6 := (plot_ite (Plot.app (lp q1) q4) (Plot.app
          (@legal_mass G κ C V F q1) q4) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q1) :); (Plot.app q5 q6 :)
        have q8 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
          res x i * if p i then mass F i else 0) q7
        have q9 := @small G κ C V F
        have q10 := @Scale.small_hFinite _ _ q9
        let q11 := @HFinset.univ q3 q10
        have q12 := @testable_sub _ (HFinset.pred q11) (@Scale.Small.testable _ _ q9)
        have q13 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q12
        have q14 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q9)
        have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q11)) (fun i => res x i * if p i then mass F i else 0) q8
        have q22 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El q3) (q18 : Plot q17) => have q19 := (Plot.app (@Scale.legal_mul G q16) (Plot.app (@legal_res G κ C V F X x q16) q18) :); have q20 := (Plot.app q19 (Plot.app
          (@legal_mass G κ C V F q16) q18) :); (plot_ite (Plot.app (lp q16) q18) q20 (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q16) :)
        have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
          if p i then res x i * mass F i else 0) q22
        have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q11)) (fun i => if p i then res x i * mass F i else 0) q23
        have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportCount q3 q11)
        have q26 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q15 q24 True.intro q0)); intro; split <;> simp

theorem pair : X.pair Y = Scale.sum (fun i => x.res i * y.res i * F.mass i) := by
  simp only [mul_assoc]
  refine x.lift_eq (lh := by exact fun I => Plot.app (Plot.app (Flag.legal_moment I) (legal_auto V I)) (legal_auto Y I))
    (lw := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (legal_res y J) ‹Plot x›)) (Plot.app (legal_mass F J) ‹Plot x›)) Y.moment (fun i => y.res i * F.mass i) ?_
  intro a p _ m
  rw [Flag.moment_bot,sub_zero,y.moment m]

theorem over : X.over Y = Scale.sum (fun i => max (x.res i - y.res i) 0 * F.mass i) := by
  rw [Flag.over_eq,(x.sup y).tr,y.tr]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), res (sup x y) i * mass F i - res y i * mass F i = max (res x i - res y i) 0 * mass F i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@legal_res G κ C V F (X ⊔ Y) (sup x y) q1) q4 :); (Plot.app (Plot.app (@Scale.legal_mul G q1) q5) (Plot.app
        (@legal_mass G κ C V F q1) q4) :)
      let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q9 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => res (sup x y) i * mass F i) q7
      have q10 := @small G κ C V F
      have q11 := @Scale.small_hFinite _ _ q10
      let q12 := @HMeasure.count q3 (@HFinset.univ q3 q11)
      have q13 := @testable_sub _ (@HFinset.pred q3 (@HFinset.univ q3 q11)) (@Scale.Small.testable _ _ q10)
      have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
      have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q10)
      have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q12) (fun i => res (sup x y) i * mass F i) q9
      have q22 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El q3) (q19 : Plot q18) => have q20 := (Plot.app (@Scale.legal_mul G q17) (Plot.app (@legal_res G κ C V F Y y q17) q19) :); (Plot.app q20 (Plot.app
        (@legal_mass G κ C V F q17) q19) :)
      have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => res y i * mass F i) q22
      have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q12) (fun i => res y i * mass F i) q23
      have q32 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El q3) (q27 : Plot q26) => have q28 := (Plot.app (@Scale.legal_sub G q25) (Plot.app (@legal_res G κ C V F X x q25) q27) :); have q29 := (Plot.app q28 (Plot.app
        (@legal_res G κ C V F Y y q25) q27) :); have q30 := (Plot.app (Plot.app (@Scale.legal_max G q25) q29) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q25) :); (Plot.app (Plot.app (@Scale.legal_mul G q25) q30) (Plot.app
        (@legal_mass G κ C V F q25) q27) :)
      have q33 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => max (res x i - res y i) 0 * mass F i) q32
      have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q12) (fun i => max (res x i - res y i) 0 * mass F i) q33
      have q35 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportCount q3 (@HFinset.univ q3 q11))
      have q36 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.sub _ q16 q24) q34 True.intro q0))
  intro i
  rw [res_sup,← sub_mul,← max_sub_sub_right,sub_self]

theorem d₁ : X.d₁ Y = Scale.sum (fun i => |x.res i - y.res i| * F.mass i) := by
  rw [Flag.d₁,x.over y,y.over x]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), max (res x i - res y i) 0 * mass F i + max (res y i - res x i) 0 * mass F i = |res x i - res y i| * mass F i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Scale.legal_sub G q1) (Plot.app (@legal_res G κ C V F X x q1) q4) :); have q6 := (Plot.app q5 (Plot.app
        (@legal_res G κ C V F Y y q1) q4) :); have q7 := (Plot.app (Plot.app (@Scale.legal_max G q1) q6) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q1) :); (Plot.app (Plot.app (@Scale.legal_mul G q1) q7) (Plot.app
        (@legal_mass G κ C V F q1) q4) :)
      let q10 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q11 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => max (res x i - res y i) 0 * mass F i) q9
      have q12 := @small G κ C V F
      have q13 := @Scale.small_hFinite _ _ q12
      let q14 := @HMeasure.count q3 (@HFinset.univ q3 q13)
      have q15 := @testable_sub _ (@HFinset.pred q3 (@HFinset.univ q3 q13)) (@Scale.Small.testable _ _ q12)
      have q16 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q15
      have q17 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q12)
      have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q14) (fun i => max (res x i - res y i) 0 * mass F i) q11
      have q26 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El q3) (q21 : Plot q20) => have q22 := (Plot.app (@Scale.legal_sub G q19) (Plot.app (@legal_res G κ C V F Y y q19) q21) :); have q23 := (Plot.app q22 (Plot.app
        (@legal_res G κ C V F X x q19) q21) :); have q24 := (Plot.app (Plot.app (@Scale.legal_max G q19) q23) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q19) :); (Plot.app (Plot.app (@Scale.legal_mul G q19) q24) (Plot.app
        (@legal_mass G κ C V F q19) q21) :)
      have q27 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => max (res y i - res x i) 0 * mass F i) q26
      have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q14) (fun i => max (res y i - res x i) 0 * mass F i) q27
      have q36 := fun (q29 : Probe) (q30 : NSA.Obj.El q29.obj → NSA.Obj.El q3) (q31 : Plot q30) => have q32 := (Plot.app (@Scale.legal_sub G q29) (Plot.app (@legal_res G κ C V F X x q29) q31) :); have q33 := (Plot.app q32 (Plot.app
        (@legal_res G κ C V F Y y q29) q31) :); have q34 := (Plot.app (@Scale.legal_mul G q29) (Plot.app (@Scale.legal_abs G q29) q33) :); (Plot.app q34 (Plot.app (@legal_mass G κ C V F q29) q31) :)
      have q37 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => |res x i - res y i| * mass F i) q36
      have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q14) (fun i => |res x i - res y i| * mass F i) q37
      have q39 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportCount q3 (@HFinset.univ q3 q13))
      have q40 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.add _ q18 q28) q38 True.intro q0))
  intro i; rw [← add_mul]; congr 1; (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := res x i - res y i
                                     let q3 := max q2 0
                                     let q4 := res y i - res x i
                                     let q5 := max q4 0
                                     let q6 := q3 + q5
                                     let q7 := |q2|
                                     have q8 := @Scale.instIsStrictOrderedRingR G
                                     let q9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
                                     let q10 := Tropic.Op.sub q9 q3 q2
                                     let q11 := Tropic.Step.zero q9
                                     let q12 := Tropic.Op.sub q9 q3 q11
                                     let q13 := Tropic.Op.sub q9 q5 q4
                                     let q14 := Tropic.Op.sub q9 q5 q11
                                     let q15 := Tropic.Op.neg q9 q2
                                     let q16 := Tropic.Op.sub q9 q7 q2
                                     let q17 := Tropic.Op.sub q9 q6 q7
                                     let q18 : (Tropic.Basis q9) := { base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q2) fun h => res y i) (Tropic.fork q9 2 (fun h => res x i) fun h =>
                                                                        q10)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q3) fun h => q12) (Tropic.fork q9 6 (fun h => q11) fun h => q4))) (Tropic.fork q9 11 (Tropic.fork q9 9
                                       (Tropic.fork q9 8 (fun h => q13) fun h => q5) (Tropic.fork q9 10 (fun h => q14) fun h => q15)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q16) fun h => q7) (Tropic.fork q9 14 (fun h =>
                                       Tropic.Op.sub q9 q7 q15) (Tropic.fork q9 15 (fun h => q6) fun h => q17)))) }
                                     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl) (Tropic.Op.subRow q9 q3 q2)
                                     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl) (Tropic.Op.subRow q9 q3 q11)
                                     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                                     have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 (res y i) 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 (res x i) 29 rfl rfl)
                                       (Tropic.Op.subRow q9 (res x i) (res y i))
                                     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 (res x i) 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 (res y i) 29 rfl rfl)
                                       (Tropic.Op.subRow q9 (res y i) (res x i))
                                     have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl)
                                       (Tropic.Op.subRow q9 q5 q11)
                                     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q13 _ (@Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q4 _ (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) q5 _
                                       (@Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) (@Tropic.Op.subRow q9 q5 q4))) _ q24
                                     have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q21) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                                     have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q11)
                                     have q28 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q27
                                     have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q28 2
                                     have q30 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q26) _ q29
                                     have q31 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) (Tropic.Op.maxX q9 q2 q11)
                                     have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q16 _ (@Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q2 _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) q7 _
                                       (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q2))) _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q15 _
                                       (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q7 _ (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q15))
                                     have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q15 _ (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q2 _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) q11 _
                                       (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) (@Tropic.Op.negRow q9 q2))) _ q33
                                     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzTimes q9 q18 _ q19 2) _ (@Tropic.Lin.rzTimes q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q20) 2)) _ q34
                                     have q36 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q11)
                                     have q37 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q36
                                     have q38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q35) (Tropic.Pack.spot (Nat.pow 29 6)) q37
                                     have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q22) _ q20) _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q23) _ (@Tropic.Lin.radd q9 q18 q13 _
                                       (@Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q4 _ (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) (@Tropic.Op.subRow q9 q5 q4)))
                                     have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q15 _ (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q7 _
                                       (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q15))) _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q17 _ (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) q7 _
                                       (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) q6 _ (@Tropic.spot_intro q9 q18 15 q6 29 rfl rfl) (@Tropic.Op.subRow q9 q6 q7)))
                                     have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 q3 _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) q6 _
                                       (@Tropic.spot_intro q9 q18 15 q6 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q18 q15 _ (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q2 _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) q11 _
                                       (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) (@Tropic.Op.negRow q9 q2))) _ q41
                                     have q43 := Tropic.Lin.ofZero _ _ false q17 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q42)
                                     let q48 := Tropic.Step.two q9
                                     have q51 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) (Tropic.Op.maxX q9 q4 q11)
                                     have q55 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q27
                                     have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q55 2
                                     have q57 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q10 _ q26) _ q56
                                     have q67 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) (Tropic.Op.negRow q9 q2)
                                     have q68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (Tropic.Op.subRow q9 q7 q2)
                                     have q69 := Tropic.Lin.rzPlus _ _ _ q68 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q7 _
                                       (Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q15)))
                                     have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzTimes q9 q18 _ (Tropic.Lin.rzNeg _ _ _ q19) 2) _ (@Tropic.Lin.rzTimes q9 q18 _ q20 2)) _
                                       (Tropic.Lin.rzPlus _ _ _ q67 _ q69)
                                     have q71 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q55
                                     have q74 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) (Tropic.Op.maxY q9 q2 q15)
                                     have q90 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) (Tropic.Op.maxX q9 q2 q15)
                                     have q92 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 15 q6 29 rfl rfl) rfl
                                     have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ q68) _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q17 _ (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) q7 _
                                       (Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) q6 _ (Tropic.spot_intro q9 q18 15 q6 29 rfl rfl) (@Tropic.Op.subRow q9 q6 q7)))
                                     have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ q19 _ q24) _ (Tropic.Lin.rzPlus _ _ _ q92 _ q93)
                                     have q95 := Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) rfl
                                     have q96 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q17 _ q94) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q95
                                     have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ q23) _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 q13 _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q4 _
                                       (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) (@Tropic.Op.subRow q9 q5 q4)) _ (@Tropic.Lin.rzNeg q9 q18 _ q24))
                                     have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q22) _ (@Tropic.Lin.rzPlus q9 q18 _ q19 _ (@Tropic.Lin.rzNeg q9 q18 _ q20))) _ q103
                                     have q105 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) q37 2
                                     have q106 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q104) _ q105
                                     have q108 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) (Tropic.Op.maxY q9 q4 q11)
                                     have q136 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Op.maxY q9 q2 q11)
                                     have q143 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q36
                                     have q144 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) q143 2
                                     have q145 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q14 _ q104) _ q144
                                     have q176 := fun (q1 : ¬q6 = q7) => have q84 := (fun (q82 : Tropic.Good q9 false false q17) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 q6 q7) q82) :); have q86 := (fun
                                       (q39 : ¬Tropic.Good q9 false false q10) => have q44 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Op.maxComp q9 q2 q11 q39) :);
                                       have q45 := (Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q44 :); have q49 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q9 q2 q11 q39) :);
                                       have q50 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) q49 :); have q60 := (fun (q58 : Tropic.Good q9 true true q10) => have q59 := (Tropic.Step.sign_zero _ q10
                                       (Tropic.Op.maxX q9 q2 q11) q58 :); (q39 q59 :) :); have q62 := (fun (q47 : ¬Tropic.Cmp q9 q48 q10 q14) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                       (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q47 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q52 :);
                                       have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q50 _ q53 :); (Tropic.Lin.finish q9 q18 true q10 true (Tropic.Pack.spot (Nat.pow 29 3))
                                       (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
                                       (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
                                       (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))))
                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q54) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q60 :) :); have q64 := (fun
                                       (q46 : ¬Tropic.Good q9 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q39 (Tropic.Op.maxComp q9 q4 q11 q46) :); have q65 := (Tropic.Lin.ofGood _ _ false q17 true _ _
                                       (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) (Classical.byContradiction q64) :); have q72 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q50 2 :); have q78 := (fun
                                       (q66 : ¬Tropic.Cmp q9 q48 q10 q16) => have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q66 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 29 12))) q73 (Tropic.Pack.spot (Nat.pow 29 14)) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ q71 _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) :);
                                       (Tropic.Lin.finish q9 q18 true q10 true (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) 2)
                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2)) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus
                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 14))))) q76 1
                                       (@Tropic.checked q9 q18 _ 29 rfl rfl) q60 :) :); have q79 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q39 :); have q80 := (Tropic.Lin.ofGood _ _ false q17 false _ _
                                       (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) (Tropic.Op.maxComp q9 q2 q15 q79) :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q65 (Tropic.Pack.spot
                                       (Nat.pow 29 14)) q80 :); (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16))
                                       (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q81) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q84 :) :);
                                       have q87 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q86) :); have q88 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) q87 :);
                                       have q89 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q88 2 :); have q99 := (fun (q97 : Tropic.Cmp q9 q48 q17 q10) => Tropic.Step.cmp_link _ _ _ _ q97 q84
                                       (Classical.byContradiction q86) :); have q100 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) q99 :); have q131 := (fun
                                       (q32 : ¬Tropic.Good q9 false false q12) => have q113 := (fun (q111 : Tropic.Good q9 true true q12) => have q112 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q9 q2 q11) q111 :); (q32 q112 :) :);
                                       have q115 := (fun (q102 : ¬Tropic.Cmp q9 q48 q12 q13) => have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q102 :); have q109 := (Tropic.Lin.plus _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q107 (Tropic.Pack.spot (Nat.pow 29 10)) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 29 3))) q88 _ q109 :); (Tropic.Lin.finish q9 q18 true q12 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))))) (Tropic.Pack.times (Tropic.Pack.spot
                                       (Nat.pow 29 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.spot (Nat.pow 29 10)))))
                                       (Tropic.Lin.plus _ _ _ _ _ q106 _ q110) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q113 :) :); have q116 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115) q32 :); have q118 := (fun
                                       (q101 : Tropic.Cmp q9 q48 q17 q14) => Tropic.Step.cmp_link _ _ _ _ q101 q84 (Tropic.Op.maxComp q9 q4 q11 q116) :); have q119 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                       (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q118 :); have q124 := (fun (q91 : ¬Tropic.Cmp q9 q48 q17 q16) => have q120 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                       (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q91 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q119 (Tropic.Pack.spot (Nat.pow 29 12)) q120 :);
                                       have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q100 _ q121 :); (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot (Nat.pow 29 16))
                                       (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
                                       (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 29 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 29 10))) (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q122) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q84 :) :); have q125 := (Tropic.Step.cmp_link _ _ _ _
                                       (Classical.byContradiction q124) q84 :); have q126 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 q7 q15) true (Tropic.Op.maxComp q9 q2 q15 q125) :); have q127 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                       (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 12)) q90 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q127 :);
                                       have q129 := (Tropic.Lin.plus _ _ _ _ _ q38 _ (Tropic.Lin.plus _ _ _ _ _ q89 _ q128) :); (Tropic.Lin.finish q9 q18 true q12 true (Tropic.Pack.spot (Nat.pow 29 5))
                                       (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot
                                       (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))))) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 29 3))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))))) q129 1 (@Tropic.checked q9 q18 _ 29 rfl rfl) q113 :) :);
                                       have q132 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q131) :); have q133 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) q132 :);
                                       have q135 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) q87 :); have q150 := (fun (q134 : ¬Tropic.Good q9 false false q14) => have q138 := (fun
                                       (q137 : ¬Tropic.Good q9 false false q13) => q134 (Tropic.Op.maxComp q9 q4 q11 q137) :); have q139 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q138) :);
                                       have q140 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q139 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) q136 (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 29 8))) q140 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q135 _ q141 :); have q148 := (fun
                                       (q146 : Tropic.Good q9 true true q14) => have q147 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q9 q4 q11) q146 :); (q134 q147 :) :); (Tropic.Lin.finish q9 q18 true q14 true (Tropic.Pack.spot
                                       (Nat.pow 29 10)) (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
                                       (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
                                       (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
                                       (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q142) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q148 :) :);
                                       have q151 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q150) :); have q152 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q151 :);
                                       have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q133 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q152 :); have q154 := (Tropic.Lin.plus _ _ _ _
                                       (Tropic.Pack.spot (Nat.pow 29 3)) q31 _ q153 :); have q161 := (fun (q159 : Tropic.Cmp q9 q48 q17 q14) => Tropic.Step.cmp_link _ _ _ _ q159 q84 (Classical.byContradiction q150) :);
                                       have q162 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q161 :); have q167 := (fun (q158 : ¬Tropic.Cmp q9 q48 q17 q16) =>
                                       have q163 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q158 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 29 10))) q162 (Tropic.Pack.spot (Nat.pow 29 12)) q163 :); have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q100 _ q164 :);
                                       (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16))
                                       (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q165) 0
                                       (@Tropic.checked q9 q18 _ 29 rfl rfl) q84 :) :); have q168 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q167) q84 :); have q169 := (Tropic.Lin.ofGood _ _ false q17 false _ _
                                       (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) (Tropic.Op.maxComp q9 q2 q15 q168) :); have q171 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl)
                                       (Classical.byContradiction q131) :); have q172 := (Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q171 :); have q174 := (fun (q155 : Tropic.Good q9 true true q13) =>
                                       have q156 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q9 q4 q11) q155 :); have q157 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q156 :);
                                       have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q157 (Tropic.Pack.spot (Nat.pow 29 14)) q169 :); (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot
                                       (Nat.pow 29 16)) (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
                                       (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot
                                       (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 29 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.spot (Nat.pow 29 14))))
                                       (Tropic.Lin.plus _ _ _ _ _ q172 _ q170) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q84 :) :);
                                       (Tropic.Lin.finish q9 q18 true q13 true (Tropic.Pack.spot (Nat.pow 29 8)) (@Tropic.spot_intro _ _ 8 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot
                                          (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 29 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q154) 0
                                          (@Tropic.checked q9 q18 _ 29 rfl rfl) q174 :)
                                     exact Classical.byContradiction q176)

end Frame.Code
end OAI.NumberTheory.RankCircuits.HX.Obj
