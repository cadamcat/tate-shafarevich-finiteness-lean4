-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth Params

open HX
set_option synthInstance.maxSize 4096

namespace Plates
variable {plain : Bool} (z : Plates plain)

variable [HotPage z]
variable {s : Slot} {p : HPrime} {m n o : Mode}
variable (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m) (hn : z.Valid n)

include hs hp hm

theorem changeY_self : z.changeY s p m m = Hom.id _ :=
  z.fly_one hs hp hm

include hn

theorem changeY_fly (ho : z.Valid o) {A} (h : z.Sub s p n o) (j : z.Flies s p m n A) :
    (z.changeY s p n o).comp (z.fly s p m n A) = z.fly s p m o A := by
  rw [changeY, ← z.fly_mul hs hp hm hn ho h j, one_mulL]

theorem fly_changeY (ho : z.Valid o) {A} (h : z.Flies s p n o A) (j : z.Sub s p m n) :
    (z.fly s p n o A).comp (z.changeY s p m n) = z.fly s p m o A := by
  rw [changeY, ← z.fly_mul hs hp hm hn ho h j, mul_oneL]

theorem changeY_comp (ho : z.Valid o) (h : z.Sub s p m n) (j : z.Sub s p n o) :
    (z.changeY s p n o).comp (z.changeY s p m n) = z.changeY s p m o :=
  z.changeY_fly hs hp hm hn ho j h

theorem fly_zero [FlightPage z] : z.fly s p m n 0 = 0 := by
  have h := z.flies_zero s p m n
  have e := z.fly_add hs hp hm hn h h
  rw [show (0:z.localMat p)+0=0 by (suffices q0 : ∀ (capture : StationField), ∀ {x16 : Nat.Primes}, ∀ (x17 : Type), @Eq ((FinEmb capture.K x16) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                      (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x17 x17 capture.K) (0 + 0) 0 from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       let q4 := z.toParams
                                       let q5 := q4.k
                                       let q10 := q4.toSettings
                                       let q11 := q10.L
                                       let q12 := NF.fin q5 p
                                       let q13 := NF.Gal q5
                                       let q22 := fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K
                                       let q23 := Arr q12 (Arr q13 (NF.mat q5 q11 q11))
                                       have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                         (fixed StationField) _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                         Nat.Primes) (fixed Nat.Primes) _ p _ q6 q14 q7 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                         (GermKit.U.standard Type) _ q12 _ (fun i => FinEmb (q2 i).K (q6 i)) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _
                                         (fun i => Gal((q2 i).K/ℚ)) q17 (@Transfer.Prog.rep_readType q1 _ _ _ _ q14) :); have q30 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 q11 q8) => have q19 := (Transfer.Prog.models_push _
                                         (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ q8 q18 q9 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q5 _ q2 q19 q3 :);
                                         have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat_1._proof_1 q5 q12 q13 q11) _ q20 :); have q24 := (Transfer.Prog.models_push _ q22 q23 _ 0 _ (fun i => 0) q20 q21 :);
                                         have q25 := (@Transfer.Prog.models_push q1 (Sigma q22) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q23 (Transfer.Prog.push
                                         ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) q22 q23 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => StationField) (fixed StationField)
                                         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q12) q13) q11) q5) 0) 0 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, FinEmb (q2 i).K
                                         (q6 i)⟩, Gal((q2 i).K/ℚ)⟩, q8 i⟩, q2 i⟩, 0⟩) (fun i => 0) q24 q21 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElArrMat_1._proof_1 q5 q12 q13 q11 0 0) _ q25 :); have q28 := (fun
                                         (q27 : ShelfModel.Sample) => @q0 (q2 q27) (q6 q27) (q8 q27) :); have q29 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q26 q21) q28 :); (Transfer.doneBase q1 _ q29 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q32 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q34 :)
                                       exact Transfer.doneClose _ _ q36); clear p hp fly_zero h e; intro capture p capture); simp] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)


theorem fly_neg [FlightPage z] {A} (h : z.Flies s p m n A) :
    z.fly s p m n (-A) = -z.fly s p m n A := by
  rw [eq_neg_iff_add_eq_zero, ← z.fly_add hs hp hm hn (z.flies_neg h) h,
    show -A+A=0 by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : Type) {A : FinEmb capture.K p → Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K}, -A + A = 0 from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q4 := fixed StationField
                       let q5 := z.toParams
                       let q6 := q5.k
                       let q11 := GermKit.U.standard Type
                       let q12 := q5.L
                       let q16 := NF.fin q6 p
                       let q22 := NF.Gal q6
                       have q31 := NF.instAddElArrMat_1._proof_1 q6 q16 q22 q12 (-A) A
                       let q40 := Arr q16 (Arr q22 (NF.mat q6 q12 q12))
                       have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q6 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q6 _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q22 _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1)
                         (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :); have q53 := (fun (q7 : ShelfModel.Sample → Nat.Primes) (q8 : Rep q1 p q7) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes)
                         (fixed Nat.Primes) _ p _ q7 q13 q8 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q16 _ (fun i => FinEmb
                         (q2 i).K (q7 i)) (@Transfer.Prog.models_empty q1) q15 :); have q51 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q1 q12 q9) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ q9
                         (@Transfer.Prog.models_empty q1) q10 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ q9 q18 q10 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q6 _ q2 q19 q3 :);
                         have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (mat q5) _ (fun i => Matrix (q9 i) (q9 i)
                         (q2 i).K) q23 q21 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (branch q5) _ (fun i => Gal((q2 i).K/ℚ) → Matrix
                         (q9 i) (q9 i) (q2 i).K) q17 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q49 := (fun (q28 : Reidx q1) (q29 : (i : ShelfModel.Sample) → FinEmb (q2 (q28.run i)).K (q7
                         (q28.run i)) → Gal((q2 (q28.run i)).K/ℚ) → Matrix (q9 (q28.run i)) (q9 (q28.run i)) (q2 (q28.run i)).K) (q30 : Rep q28.stage A q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q6 _
                         (fun i => q2 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q7
                         (q28.run i)) q32 (Rep.reidx q8 q28) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q16 _ (fun i => FinEmb (q2
                         (q28.run i)).K (q7 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q22 _ (fun i => Gal((q2 (q28.run i)).K/ℚ)) q35
                         (@Transfer.Prog.rep_readType _ _ _ _ _ q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ (fun i => q9 (q28.run i)) q36 (@Rep.reidx q1 q11 _ _ q9 q10 q28) :);
                         have q38 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q6 _ (fun i => q2 (q28.run i)) q37 (@Rep.reidx q1 q4 _ _ q2 q3 q28) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
                         (NF.instNegElArrMat_1._proof_1 q6 q16 q22 q12 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q29 q38 q30) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q40 _
                         (-A) _ (fun i => -q29 i) q38 q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q40 _ A _ q29 q41 q30 :);
                         have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat_1._proof_1 q6 q16 q22 q12) _ q38 :); have q44 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q42) q43 :); have q47 := (fun
                         (q45 : ShelfModel.Sample) => @q0 (q2 (q28.run q45)) (q7 (q28.run q45)) (q9 (q28.run q45)) (q29 q45) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q44 q47) :) :); (Transfer.discharge _ _
                         (localMat q5 p) _ _ q27 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q53 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q55 :)
                       exact Transfer.doneClose _ _ q57); clear p hp fly_neg A h; intro capture p capture A); simp, z.fly_zero hs hp hm hn]


omit hn in
theorem brY_one : z.brY s p m m 1 = Hom.id _ := by
  rw [brY, atPrime_one]; exact z.fly_one hs hp hm

theorem brY_zero [FlightPage z] : z.brY s p m n 0 = 0 := by
  rw [brY, atPrime_zero]; exact z.fly_zero hs hp hm hn

theorem brY_add {A B} (h : z.FliesB s p m n A) (j : z.FliesB s p m n B) :
    z.brY s p m n (A+B) = z.brY s p m n A + z.brY s p m n B := by
  rw [brY, atPrime_add]; exact z.fly_add hs hp hm hn h j

theorem brY_neg [FlightPage z] {A} (h : z.FliesB s p m n A) :
    z.brY s p m n (-A) = -z.brY s p m n A := by
  rw [brY, atPrime_neg]; exact z.fly_neg hs hp hm hn h

theorem brY_mul (ho : z.Valid o) {A B} (h : z.FliesB s p n o A) (j : z.FliesB s p m n B) :
    z.brY s p m o (A*B) = (z.brY s p n o A).comp (z.brY s p m n B) := by
  rw [brY, atPrime_mul]; exact z.fly_mul hs hp hm hn ho h j

theorem radY_brY {A} (h : z.FliesB s p m n A) (a) :
    (z.radY s p n a).comp (z.brY s p m n A) =
      (z.brY s p m n A).comp (z.radY s p m a) :=
  z.radY_fly hs hp hm hn h _

theorem resY_brY {t A} (ht : t ≤ s) (h : z.FliesB s p m n A) :
    (z.resY s t p n).comp (z.brY s p m n A) =
      (z.brY t p m n A).comp (z.resY s t p m) :=
  z.resY_fly hs ht hp hm hn h


omit hn in
theorem verY_one : z.verY s p m m 1 = Hom.id _ := by
  rw [verY, vertical_one]; exact z.fly_one hs hp hm

theorem verY_zero [FlightPage z] : z.verY s p m n 0 = 0 := by
  rw [verY, vertical_zero]; exact z.fly_zero hs hp hm hn

theorem verY_add {A B} (h : z.FliesV s p m n A) (j : z.FliesV s p m n B) :
    z.verY s p m n (A+B) = z.verY s p m n A + z.verY s p m n B := by
  rw [verY, vertical_add]; exact z.fly_add hs hp hm hn h j

theorem verY_neg [FlightPage z] {A} (h : z.FliesV s p m n A) :
    z.verY s p m n (-A) = -z.verY s p m n A := by
  rw [verY, vertical_neg]; exact z.fly_neg hs hp hm hn h

theorem verY_mul (ho : z.Valid o) {A B} (h : z.FliesV s p n o A) (j : z.FliesV s p m n B) :
    z.verY s p m o (A*B) = (z.verY s p n o A).comp (z.verY s p m n B) := by
  rw [verY, vertical_mul]; exact z.fly_mul hs hp hm hn ho h j

theorem radY_verY {A} (h : z.FliesV s p m n A) (a) :
    (z.radY s p n a).comp (z.verY s p m n A) =
      (z.verY s p m n A).comp (z.radY s p m a) :=
  z.radY_fly hs hp hm hn h _

theorem resY_verY {t A} (ht : t ≤ s) (h : z.FliesV s p m n A) :
    (z.resY s t p n).comp (z.verY s p m n A) =
      (z.verY t p m n A).comp (z.resY s t p m) :=
  z.resY_fly hs ht hp hm hn h


variable [FlightPage z]

theorem powY_fly {A} (h : z.Flies s p m n A) (e) :
    (z.powY s p n e).comp (z.fly s p m n A) =
      (z.fly s p m n A).comp (z.powY s p m e) := by
  unfold powY verY
  rw [← z.fly_mul hs hp hm hn hn (z.flies_pow _ _ _ _) h,
    ← z.fly_mul hs hp hm hm hn h (z.flies_pow _ _ _ _), powComm]


omit hn

theorem radY_powY (e a) :
    (z.radY s p m a).comp (z.powY s p m e) =
      (z.powY s p m e).comp (z.radY s p m a) :=
  z.radY_verY hs hp hm hm (z.flies_pow ..) _

theorem resY_powY {t} (ht : t ≤ s) (e) :
    (z.resY s t p m).comp (z.powY s p m e) =
      (z.powY t p m e).comp (z.resY s t p m) :=
  z.resY_verY hs hp hm hm ht (z.flies_pow ..)

omit [FlightPage z] in
theorem powY_zero : z.powY s p m 0 = Hom.id _ := by
  rw [powY, show ((0 : ℕˢ) : ℤˢ) = 0 by (suffices q0 : @Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)))) (@OfNat.ofNat Int (nat_lit 0)
                                           (@Zero.toOfNat0 Int (@MulZeroClass.toZero Int (@instMulZeroClassOfSemiring Int Int.instSemiring)))) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                            have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                            have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt 0) _ q2
                                            have q4 := Transfer.tr_eq _ _ (hnatCast 0) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                            exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); simp, powMat_zero]
  exact z.verY_one hs hp hm

theorem powY_add (e d) :
    z.powY s p m (e+d) = (z.powY s p m e).comp (z.powY s p m d) := by
  rw [powY, show ((e+d : ℕˢ) : ℤˢ) = e+(d:ℤˢ) by (suffices q0 : ∀ (e d : ℕ), Nat.cast (e + d) = HAdd.hAdd (α := ℤ) (Nat.cast e) (Nat.cast d) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q11 := @instAddHy._proof_1 ℤ Int.instAdd (hnatCast e) (hnatCast d)
                                                     have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 e q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q2
                                                       (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt e) _ q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       ℤ) (fixed ℤ) _ (hnatCast e) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 d q4) =>
                                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat e d) _ q7 :);
                                                       have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (e + d) _ (fun i => q2 i + q4 i) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@hnatCast._proof_1 ℤ instNatCastInt (e + d)) _ q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                       have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt d) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast d) _
                                                       (fun i => Nat.cast (q4 i)) q13 q15 :); have q17 := (Transfer.tr_eq _ _ (hnatCast (e + d)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q16) :); have q19 := (fun
                                                       (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std q1 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                                     exact Transfer.doneClose _ _ q25); clear e d; intro e d); simp, powMat_add]
  exact z.verY_mul hs hp hm hm hm (z.flies_pow ..) (z.flies_pow ..)

theorem verY_twist {e} (hv : z.Valid (m.twist e)) :
    (z.verY s p m (m.twist e) (z.powMat p e)).Bijective := by
  have h := z.flies_twist s p m e
  have j := z.flies_twist_neg s p m e
  apply Hom.bijective_of_inverse (z.verY s p (m.twist e) m (z.powMat p (-e)))

  · intro x
    rw [← Hom.comp_apply, ← z.verY_mul hs hp hm hv hm j h, ← powMat_add,
      neg_add_cancel, powMat_zero, z.verY_one hs hp hm, Hom.id_apply]
  · intro y
    rw [← Hom.comp_apply, ← z.verY_mul hs hp hv hm hv h j, ← powMat_add,
      add_neg_cancel, powMat_zero, z.verY_one hs hp hv, Hom.id_apply]

omit [HotPage z] hs hp hm in
theorem sub_twist (s p m) (e : ℕˢ) : z.Sub s p (m.twist e) m :=
  z.sub_shape (by simp) (by rw [Mode.shift_twist]; (suffices q0 : ∀ (m : Gauge) (e : ℕ), m.shift ≤ m.shift + Nat.cast e from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q9 := @instAddHy._proof_1 ℤ Int.instAdd (Mode.shift m) (hnatCast e)
                                                       have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
                                                         (fixed Gauge) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 m) _ q6 :); have q8 := (Transfer.Prog.models_push _
                                                         (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift m) _ (fun i => (q2 i).shift) (@Transfer.Prog.models_empty q1) q7 :); have q18 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 e q4) =>
                                                         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (@hnatCast._proof_1 ℤ instNatCastInt e) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast e) _ (fun i => Nat.cast (q4 i)) q8 q11 :);
                                                         have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift m + hnatCast e) _ (fun i => (q2 i).shift + Nat.cast (q4 i)) q8
                                                         (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)
                                                         (q4 q15) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q20 :)
                                                       exact Transfer.doneClose _ _ q22); clear m e; intro m e); simp) s p

theorem range_powY {e : ℕˢ} (hv : z.Valid (m.twist e)) :
    (z.powY s p m e).range = (z.changeY s p (m.twist e) m).range := by
  have eq : _ = z.powY s p m e :=
    z.changeY_fly hs hp hm hv hm (z.sub_twist ..) (z.flies_twist ..)
  change (z.changeY s p (m.twist e) m).comp
    (z.verY s p m (m.twist e) (z.powMat p e)) = _ at eq
  rw [← eq, Hom.range, Hom.image_comp, Hom.image_top,
    (z.verY_twist hs hp hm hv).2.range, Hom.image_top]


theorem dim_powY {e : ℕˢ} (he : z.d.Mod (z.load e)) :
    (z.powY s p m e).range.dim = z.unit * (z.B * z.G.res s.mu - z.G.res (z.fare p e * s.nu)) := by
  have hv := hm.twist he
  rw [z.range_powY hs hp hm hv, z.dim_changeY_mass hs hp hv hm (z.sub_twist ..),
    z.cost_twist_mass hs hp hm he]
  ring

end Plates
end OAI.NumberTheory.RankCircuits.Square
