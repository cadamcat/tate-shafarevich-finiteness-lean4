-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.Integer

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA.Scale

set_option synthInstance.maxSize 4096

/-- Rows indexed by I, columns by J. -/
@[ext]
structure MatZ (G : Scale) (I J : Obj.{0}) [G.Small I] [G.Small J] where
  entry : I → J → G.Integer
  legal : Legal entry

namespace MatZ

variable {G : Scale} {I J K : Obj.{0}} [G.Small I] [G.Small J] [G.Small K]

instance : CoeFun (G.MatZ I J) (fun _ => I → J → G.Integer) := ⟨entry⟩

/-- Underlying internal integer matrix; `raw_apply` gives the original entries. -/
def raw (A : G.MatZ I J) : I ⟶ᵢ J ⟶ᵢ ℤˢ :=
  ipack fun i => ipack fun j => (A i j : ℤˢ)

instance : Law (G.MatZ I J) (internalSpace Dyn.{0}) := Law.pull raw
instance : AllLegal (G.MatZ I J) := ⟨fun A => legal_all A.raw⟩

theorem legal_raw : Legal (@raw G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj), Plot x → ∀ (x_1 : Obj.El ↑I → Obj), Plot x_1 → ∀ (x_2 : ∀ (i : Obj.El ↑I), Small G (x i)), Plot x_2 → ∀ (x_3 : ∀ (i : Obj.El ↑I), Small G
    (x_1 i)), Plot x_3 → ∀ (x_4 : (i : Obj.El ↑I) → MatZ G (x i) (x_1 i)), Plot x_4 → Plot fun i => raw (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun
    fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) (fun j => x_1 (ieval r_1 (ieval r_2
    (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a_2 r_2) r_3) (fun j => x_3 (ieval r_3 j)) (Plot.reindex a_3 r_3) x_4 a_4
  refine fun T I hI J hJ m hm n hn A hA => (?_ : Plot fun i => raw (A i))
  exact hA

theorem legal_mk : Legal (@MatZ.mk G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj.{0}), Plot (α := fun i => Obj) (S := internalSpace Dyn) x → ∀ (x_1 : Obj.El ↑I → Obj.{0}), Plot (α := fun i => Obj) (S := internalSpace Dyn) x_1 → ∀ (x_2 : ∀ (i : Obj.El ↑I), Small G
    (x i)), Plot (α := fun i => Small G (x i)) (S := trivialSpace Unit) x_2 → ∀ (x_3 : ∀ (i : Obj.El ↑I), Small G (x_1 i)), Plot (α := fun i => Small G (x_1 i)) (S := trivialSpace Unit) x_3 → ∀ (x_4 : (i : Obj.El ↑I) → Obj.El (x i) → Obj.El
    (x_1 i) → Integer G), Plot (α := fun i => Obj.El (x i) → Obj.El (x_1 i) → Integer G) (S := Space.hom (internalSpace Dyn) (Space.hom (internalSpace Dyn) (internalSpace Dyn))) x_4 → ∀ (x_5 : ∀ (i : Obj.El ↑I), Legal (x_4 i)), Plot
    (α := fun i => Legal (x_4 i)) (S := trivialSpace Unit) x_5 → Plot (α := fun i => MatZ G (x i) (x_1 i)) (S := internalSpace Dyn) fun i => { entry := x_4 i, legal := x_5 i } from fun I => plot_fun (α := fun i => Obj) (β := fun i x =>
    {J : Obj.{0}} → [inst : Small G x] → [inst_1 : Small G J] → (entry : Obj.El x → Obj.El J → Integer G) → Legal entry → MatZ G x J) fun J r x a => plot_fun (α := fun i => Obj) (β := fun i x_1 => [inst : Small G
    (x i)] → [inst_1 : Small G x_1] → (entry : Obj.El (x i) → Obj.El x_1 → Integer G) → Legal entry → MatZ G (x i) x_1) fun J_1 r x_1 a_1 => plot_fun (α := fun i => Small G (x (ieval r i))) (β := fun i x_2 => [inst : Small G
    (x_1 i)] → (entry : Obj.El (x (ieval r i)) → Obj.El (x_1 i) → Integer G) → Legal entry → MatZ G (x (ieval r i)) (x_1 i)) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => Small G (x_1 (ieval r_1 i))) (β := fun i x_3 => (entry : Obj.El (x
    (ieval r (ieval r_1 i))) → Obj.El (x_1 (ieval r_1 i)) → Integer G) → Legal entry → MatZ G (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i))) fun J_3 r_2 x_3 a_3 => plot_fun (α := fun i => Obj.El (x (ieval r (ieval r_1
    (ieval r_2 i)))) → Obj.El (x_1 (ieval r_1 (ieval r_2 i))) → Integer G) (β := fun i x_4 => Legal x_4 → MatZ G (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i)))) fun J_4 r_3 x_4 a_4 => plot_fun (α := fun i => Legal
    (x_4 i)) (β := fun i x_5 => MatZ G (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun J_5 r_4 x_5 a_5 => h J_5 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))
    (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun i => Obj) a r) r_1) r_2) r_3) r_4) (fun j => x_1 (ieval r_1 (ieval r_2
    (ieval r_3 (ieval r_4 j))))) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun i => Obj) a_1 r_1) r_2) r_3) r_4) (fun j => x_2 (ieval r_2 (ieval r_3
    (ieval r_4 j)))) (Plot.reindex (α := fun j => Small G (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j)))))) (Plot.reindex (α := fun j => Small G (x (ieval r (ieval r_1 (ieval r_2 j))))) (Plot.reindex (α := fun i => Small G (x (ieval r
    (ieval r_1 i)))) a_2 r_2) r_3) r_4) (fun j => x_3 (ieval r_3 (ieval r_4 j))) (Plot.reindex (α := fun j => Small G (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (α := fun i => Small G (x_1 (ieval r_1
    (ieval r_2 i)))) a_3 r_3) r_4) (fun j => x_4 (ieval r_4 j)) (Plot.reindex (α := fun i => Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) → Obj.El (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) → Integer G) a_4 r_4) x_5 a_5
  refine fun T I hI J hJ m hm n hn f hf e he => (?_ : Plot (α := fun i => MatZ G (I i) (J i)) (S := internalSpace Dyn) fun i => { entry := f i, legal := e i })
  exact show Plot (fun k => ipack fun i => ipack fun j => (f k i j : ℤˢ)) from by exact plot_ipack hI (Transfer.Prog.plot_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Transfer.Prog.plot_push
                                                                                    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty T) hJ) (legal_auto
                                                                                    (fixed ℤ) T))) (plot_fun fun J_1 r x a => plot_ipack (Plot.app (Plot.asLegal hJ J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))) (legal_auto
    (fixed ℤ) J_1) (plot_fun fun J_2 r_1 x_1 a_1 => plot_val (Plot.app (Plot.app (Plot.app (Plot.asLegal hf J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a J_2)
    (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_1)))

theorem raw_apply (A : G.MatZ I J) (i j) : A.raw i j = A i j := by
  unfold raw
  cases A; dsimp
  (rw [ipack_apply,ipack_apply]; exacts [(by rename_i p4_1 p4_2 p4_3 p4_4; exact fun I_1 => plot_fun fun J_1 r x a => plot_val (Plot.app (Plot.app (‹Legal p4_3› J_1)
     (legal_auto i J_1)) a)), (by rename_i p4_1 p4_2 p4_3 p4_4; exact fun I_1 => plot_fun fun J_1 r x a => plot_ipack (legal_auto J J_1) (legal_auto (fixed ℤ) J_1) (plot_fun fun J_2 r x_1 a_1 => plot_val (Plot.app (Plot.app
     (‹Legal p4_3› J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) a_1)))])

theorem legal_entry : Legal (@entry G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj), Plot x → ∀ (x_1 : Obj.El ↑I → Obj), Plot x_1 → ∀ (x_2 : ∀ (i : Obj.El ↑I), Small G (x i)), Plot x_2 → ∀ (x_3 : ∀ (i : Obj.El ↑I), Small G
    (x_1 i)), Plot x_3 → ∀ (x_4 : (i : Obj.El ↑I) → MatZ G (x i) (x_1 i)), Plot x_4 → ∀ (x_5 : (i : Obj.El ↑I) → Obj.El (x i)), Plot x_5 → ∀ (x_6 : (i : Obj.El ↑I) → Obj.El (x_1 i)), Plot x_6 → Plot fun i => (x_4 i).entry (x_5 i)
    (x_6 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 =>
    h J_6 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5) (fun j => x_1 (ieval r_1
    (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))) (Plot.reindex
    (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5) (fun j => x_3 (ieval r_3 (ieval r_4 (ieval r_5 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5) (fun j => x_4 (ieval r_4 (ieval r_5 j))) (Plot.reindex
    (Plot.reindex a_4 r_4) r_5) (fun j => x_5 (ieval r_5 j)) (Plot.reindex a_5 r_5) x_6 a_6
  refine fun T I hI J hJ m hm n hn A hA i hi j hj => (?_ : Plot fun i_1 => (A i_1).entry (i i_1) (j i_1))
  change Plot (fun k => (A k (i k) (j k) : ℤˢ))
  simp_rw [←raw_apply]
  exact Plot.app
          (Plot.app (Plot.app (Plot.app (legal_ieval T) hJ) (legal_auto (fixed ℤ) T))
            (Plot.app
              (Plot.app
                (Plot.app (Plot.app (legal_ieval T) hI)
                  (Transfer.Prog.plot_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty T)
                        hJ)
                      (legal_auto (fixed ℤ) T))))
                (Plot.app
                  (Plot.app (Plot.app (Plot.app (Plot.app (legal_raw T) hI) hJ) (plot_proof fun i => m i))
                    (plot_proof fun i => n i))
                  hA))
              hi))
          hj

instance : Zero (G.MatZ I J) := ⟨⟨fun _ _ => 0, by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x a => legal_auto 0 J_2⟩⟩
instance : Add (G.MatZ I J) := ⟨fun A B => ⟨fun i j => A i j + B i j, by (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1 qi2 _
                                                                          let q6 := internalSpace Dyn
                                                                          have q24 := @Subring.instSubringClass (Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
                                                                          have q25 := @SubringClass.toSubsemiringClass _ _ _ _ q24
                                                                          exact fun (q1 : Probe) => have q27 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El I) (q5 : Plot q4) => have q23 := (fun
                                                                            (q7 : Probe) (q8 : Obj.El (Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → Obj.El J) (q10 : Plot q9) => have q11 := (@legal_auto _ _ _ (instAllLegalEl
                                                                            (GermKit.U.standard Type)) I q7 :); have q12 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) J q7 :); have q14 := (@Plot.app _ _ _ _ _ _ _ _
                                                                            (Plot.app (Plot.app (@legal_entry G q7) q11) q12) (fun (q13 : Obj.El q7.obj) => qi1) (plot_proof (fun (q13 : Obj.El q7.obj) => qi1)) :);
                                                                            have q16 := (@Plot.app _ _ _ _ _ _ _ _ q14 (fun (q15 : Obj.El q7.obj) => qi2) (plot_proof (fun (q15 : Obj.El q7.obj) => qi2)) :); have q17 := (@legal_auto _ _ _
                                                                            (@instAllLegal _ _ _ qi1 qi2) A q7 :); have q18 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q19 := (Plot.app (Plot.app q16 q17)
                                                                            (Plot.app (Plot.asLegal q5 q7) q18) :); have q20 := (Plot.app (@Integer.legal_add G q7) (Plot.app q19 q10) :); have q21 := (@legal_auto _ _ _
                                                                            (@instAllLegal _ _ _ qi1 qi2) B q7 :); have q22 := (Plot.app (Plot.app q16 q21) (Plot.app (Plot.asLegal q5 q7) q18) :); (Plot.app q20 (Plot.app q22 q10) :) :);
                                                                            (@plot_fun q2 (fun i => Obj.El J) (fun i x => Integer G) q6 q6 (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawSubtype fun x => x ∈ intRing G) (fun i j =>
                                                                            A.entry (q4 i) j + B.entry (q4 i) j) q23 :) :); (@plot_fun q1 (fun i => Obj.El I) (fun i x => Obj.El J → Integer G) q6 (Space.hom q6 q6) (fun i =>
                                                                                                                               instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i i_1 j =>
                                                                                                                               A.entry i_1 j + B.entry i_1 j) q27 :))⟩⟩
instance : Neg (G.MatZ I J) := ⟨fun A => ⟨fun i j => -A i j, by (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 qi2 _
                                                                 let q6 := internalSpace Dyn
                                                                 have q22 := @Subring.instSubringClass (Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
                                                                 have q23 := @SubringClass.toNegMemClass _ _ _ _ q22
                                                                 exact fun (q1 : Probe) => have q25 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El I) (q5 : Plot q4) => have q21 := (fun (q7 : Probe)
                                                                   (q8 : Obj.El (Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → Obj.El J) (q10 : Plot q9) => have q11 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) I q7 :);
                                                                   have q12 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) J q7 :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (@legal_entry G q7) q11) q12)
                                                                   (fun (q13 : Obj.El q7.obj) => qi1) (plot_proof (fun (q13 : Obj.El q7.obj) => qi1)) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q14 (fun (q15 : Obj.El q7.obj) => qi2)
                                                                   (plot_proof (fun (q15 : Obj.El q7.obj) => qi2)) :); have q17 := (@legal_auto _ _ _ (@instAllLegal _ _ _ qi1 qi2) A q7 :); have q18 := (Plot.app
                                                                   (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q19 := (Plot.app (Plot.app q16 q17) (Plot.app (Plot.asLegal q5 q7) q18) :); (Plot.app
                                                                   (@Integer.legal_neg G q7) (Plot.app q19 q10) :) :); (@plot_fun q2 (fun i => Obj.El J) (fun i x => Integer G) q6 q6 (fun i => instLawElInternalSpaceDyn J) (fun i x =>
                                                                   instLawSubtype fun x => x ∈ intRing G) (fun i j => -A.entry (q4 i) j) q21 :) :);
                                                                   (@plot_fun q1 (fun i => Obj.El I) (fun i x => Obj.El J → Integer G) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i i_1 j =>
                                                                      -A.entry i_1 j) q25 :))⟩⟩

set_option maxRecDepth 100000 in
theorem legal_zero : Legal
    (fun I J [G.Small I] [G.Small J] => (0 : G.MatZ I J)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q33 := internalSpace Dyn
                                                                 let q38 := fun x => x ∈ intRing G
                                                                 have q39 := @instAllLegalSubtype _ _ _ (instAllLegalEl (fixed ℤ)) q38
                                                                 have q56 := @Subring.instSubringClass (Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
                                                                 have q57 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ (@SubringClass.toSubsemiringClass _ _ _ _ q56)
                                                                 have q58 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q57
                                                                 let q72 := Space.hom (trivialSpace Unit) (Space.hom (trivialSpace Unit) q33)
                                                                 exact fun (q1 : Probe) => have q74 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) => have q71 := (fun
                                                                   (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : Obj.El.{3} (Probe.obj q6) → Obj.{0}) (q9 : Plot q8) => have q69 := (fun (q10 : Probe) (q11 : Obj.El
                                                                   (Arr q10.obj q6.obj)) (q12 : ∀ (j : Obj.El q10.obj), Small G (q4 (ieval q7 (ieval q11 j)))) (q13 : Plot q12) => have q67 := (fun (q14 : Probe) (q15 : Obj.El
                                                                   (Arr q14.obj q10.obj)) (q16 : ∀ (j : Obj.El q14.obj), Small G (q8 (ieval q11 (ieval q15 j)))) (q17 : Plot q16) => have q18 := (Plot.app
                                                                   (@legal_ieval_const q14.obj q10.obj q15 q14) (plot_id q14) :); have q19 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q14) q18 :); have q20 := (Plot.app
                                                                   (@legal_ieval_const q6.obj q2.obj q7 q14) q19 :); have q21 := (Plot.app (@legal_mk G q14) (Plot.app (Plot.asLegal q5 q14) q20) :); have q22 := (Plot.app q21 (Plot.app
                                                                   (Plot.asLegal q9 q14) q19) :); have q24 := (fun (q23 : Obj.El q14.obj) => q12 (ieval q15 q23) :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 q24 (@plot_proof q14 _ q24) :);
                                                                   have q27 := (plot_proof (fun (q26 : Obj.El q14.obj) => q16 q26) :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q25 (fun (q26 : Obj.El q14.obj) => q16 q26) q27 :);
                                                                   have q42 := (fun (q29 : Probe) (q30 : Obj.El (Arr q29.obj q14.obj)) (q31 : (j : Obj.El q29.obj) → Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q30 j))))))
                                                                   (q32 : Plot q31) => have q40 := (fun (q34 : Probe) (q35 : Obj.El (Arr q34.obj q29.obj)) (q36 : (j : Obj.El q34.obj) → Obj.El (q8 (ieval q11 (ieval q15 (ieval q30
                                                                   (ieval q35 j)))))) (q37 : Plot q36) => @legal_auto _ _ _ q39 0 q34 :); (@plot_fun q29 (fun i => Obj.El (q8 (ieval q11 (ieval q15 (ieval q30 i))))) (fun i x =>
                                                                   Integer G) q33 q33 (fun i => instLawElInternalSpaceDyn (q8 (ieval q11 (ieval q15 (ieval q30 i))))) (fun i x => instLawSubtype q38) (fun i x => 0) q40 :) :);
                                                                   have q43 := (@plot_fun q14 (fun i => Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 i))))) (fun i x => Obj.El (q8 (ieval q11 (ieval q15 i))) → Integer G) q33 (Space.hom q33 q33)
                                                                   (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q15 i))))) (fun i x => instLawForallHom) (fun i x x_1 => 0) q42 :);
                                                                   have q64 : (∀ (q44 : Obj.El q14.obj) (q45 : Probe), Plot (α := fun (i : Obj.El q45.obj) => Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 q44)))) → Obj.El (q8 (ieval q11
                                                                     (ieval q15 q44))) → Integer G) (S := Space.hom q33 (Space.hom q33 q33)) fun (i : Obj.El q45.obj) (x : Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 q44))))) (x_1 : Obj.El (q8
                                                                     (ieval q11 (ieval q15 q44)))) => OfNat.ofNat (nat_lit 0)) := (fun (q44 : Obj.El q14.obj) => let q49 := (q4 (ieval q7 (ieval q11 (ieval q15 q44))) :); let q54 := (q8
                                                                   (ieval q11 (ieval q15 q44)) :); (fun (q45 : Probe) => have q61 := (fun (q46 : Probe) (q47 : Obj.El (Arr q46.obj q45.obj)) (q48 : Obj.El q46.obj → Obj.El q49)
                                                                   (q50 : Plot q48) => have q59 := (fun (q51 : Probe) (q52 : Obj.El (Arr q51.obj q46.obj)) (q53 : Obj.El q51.obj → Obj.El q54) (q55 : Plot q53) =>
                                                                   @legal_auto _ _ _ q39 0 q51 :); (@plot_fun q46 (fun i => Obj.El q54) (fun i x => Integer G) q33 q33 (fun i => instLawElInternalSpaceDyn q54) (fun i x => instLawSubtype q38)
                                                                   (fun i x => 0) q59 :) :); (@plot_fun q45 (fun i => Obj.El q49) (fun i x => Obj.El q54 → Integer G) q33 (Space.hom q33 q33) (fun i => instLawElInternalSpaceDyn q49)
                                                                   (fun i x => instLawForallHom) (fun i x x_1 => 0) q61 :) :) :); have q65 := (@plot_proof _ (fun (i : Obj.El q14.obj) => Legal (α := Obj.El (q4 (ieval q7 (ieval q11
                                                                   (ieval q15 i)))) → Obj.El (q8 (ieval q11 (ieval q15 i))) → Integer G) fun (x : Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 i))))) (x_1 : Obj.El (q8 (ieval q11
                                                                   (ieval q15 i)))) => OfNat.ofNat (nat_lit 0)) q64 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q28 q43) q64 q65 :) :); (@plot_fun q10 (fun i => Small G (q8 (ieval q11 i)))
                                                                   (fun i => @MatZ G (q4 (ieval q7 (ieval q11 i))) (q8 (ieval q11 i)) (q12 i)) (trivialSpace Unit) q33 (fun i => instLawTrivialSpaceUnit (Small G (q8 (ieval q11 i)))) (fun i =>
                                                                   @instLawInternalSpaceDyn G (q4 (ieval q7 (ieval q11 i))) (q8 (ieval q11 i)) (q12 i)) (fun i [Small G (q8 (ieval q11 i))] => 0) q67 :) :); (@plot_fun q6 (fun i => Small G (q4
                                                                   (ieval q7 i))) (fun i x => [inst : Small G (q8 i)] → MatZ G (q4 (ieval q7 i)) (q8 i)) (trivialSpace Unit) (Space.hom (trivialSpace Unit) q33) (fun i =>
                                                                   instLawTrivialSpaceUnit (Small G (q4 (ieval q7 i)))) (fun i x => instLawForallHom) (fun i [Small G (q4 (ieval q7 i))] [Small G (q8 i)] => 0) q69 :) :); (@plot_fun q2
                                                                   (fun i => Obj) (fun i x => [inst : Small G (q4 i)] → [inst_1 : Small G x] → MatZ G (q4 i) x) (internalSpace Dyn) q72 (fun i => instLawElInternalSpaceDyn
                                                                   (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i J [Small G (q4 i)] [Small G J] => 0) q71 :) :);
                                                                   (@plot_fun q1 (fun i => Obj) (fun i x => (J : Obj) → [inst : Small G x] → [inst_1 : Small G J] → MatZ G x J) (internalSpace Dyn) (Space.hom (internalSpace Dyn) q72)
                                                                      (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i I J [Small G I] [Small G J] => 0) q74 :))
set_option maxRecDepth 100000 in
theorem legal_add : Legal
    (fun I J [G.Small I] [G.Small J] (A B : G.MatZ I J) => A+B) := by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q22 := internalSpace Dyn
                                                                       let q73 := Space.hom q22 q22
                                                                       have q103 := @Subring.instSubringClass (Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
                                                                       have q104 := @SubringClass.toSubsemiringClass _ _ _ _ q103
                                                                       let q118 := Space.hom q22 q73
                                                                       let q121 := Space.hom (trivialSpace Unit) q118
                                                                       let q124 := Space.hom (trivialSpace Unit) q121
                                                                       exact fun (q1 : Probe) => have q126 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) => have q123 := (fun
                                                                         (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : Obj.El.{3} (Probe.obj q6) → Obj.{0}) (q9 : Plot q8) => have q120 := (fun (q10 : Probe) (q11 : Obj.El
                                                                         (Arr q10.obj q6.obj)) (q12 : ∀ (j : Obj.El q10.obj), Small G (q4 (ieval q7 (ieval q11 j)))) (q13 : Plot q12) => have q117 := (fun (q14 : Probe) (q15 : Obj.El
                                                                         (Arr q14.obj q10.obj)) (q16 : ∀ (j : Obj.El q14.obj), Small G (q8 (ieval q11 (ieval q15 j)))) (q17 : Plot q16) => have q115 := (fun (q18 : Probe) (q19 : Obj.El
                                                                         (Arr q18.obj q14.obj)) (q20 : (j : Obj.El q18.obj) → MatZ G (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 j))))) (q8 (ieval q11 (ieval q15 (ieval q19 j)))))
                                                                         (q21 : Plot q20) => have q113 := (fun (q23 : Probe) (q24 : Obj.El (Arr q23.obj q18.obj)) (q25 : (j : Obj.El q23.obj) → MatZ G (q4 (ieval q7 (ieval q11 (ieval q15
                                                                         (ieval q19 (ieval q24 j)))))) (q8 (ieval q11 (ieval q15 (ieval q19 (ieval q24 j)))))) (q26 : Plot q25) => have q27 := (Plot.app
                                                                         (@legal_ieval_const q23.obj q18.obj q24 q23) (plot_id q23) :); have q28 := (Plot.app (@legal_ieval_const q18.obj q14.obj q19 q23) q27 :); have q29 := (Plot.app
                                                                         (@legal_ieval_const q14.obj q10.obj q15 q23) q28 :); have q30 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q23) q29 :); have q31 := (Plot.app
                                                                         (@legal_ieval_const q6.obj q2.obj q7 q23) q30 :); have q32 := (Plot.app (@legal_mk G q23) (Plot.app (Plot.asLegal q5 q23) q31) :); have q33 := (Plot.app q32 (Plot.app
                                                                         (Plot.asLegal q9 q23) q30) :); have q35 := (fun (q34 : Obj.El q23.obj) => q12 (ieval q15 (ieval q19 (ieval q24 q34))) :);
                                                                         have q36 := (@Plot.app _ _ _ _ _ _ _ _ q33 q35 (@plot_proof q23 _ q35) :); have q38 := (fun (q37 : Obj.El q23.obj) => q16 (ieval q19 (ieval q24 q37)) :);
                                                                         have q39 := (@Plot.app _ _ _ _ _ _ _ _ q36 q38 (@plot_proof q23 _ q38) :); have q72 := (fun (q40 : Probe) (q41 : Obj.El (Arr q40.obj q23.obj))
                                                                         (q42 : (j : Obj.El q40.obj) → Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 (ieval q24 (ieval q41 j)))))))) (q43 : Plot q42) => have q70 := (fun (q44 : Probe)
                                                                         (q45 : Obj.El (Arr q44.obj q40.obj)) (q46 : (j : Obj.El q44.obj) → Obj.El (q8 (ieval q11 (ieval q15 (ieval q19 (ieval q24 (ieval q41 (ieval q45 j))))))))
                                                                         (q47 : Plot q46) => have q48 := (Plot.app (@legal_ieval_const q44.obj q40.obj q45 q44) (plot_id q44) :); have q49 := (Plot.app
                                                                         (@legal_ieval_const q40.obj q23.obj q41 q44) q48 :); have q50 := (Plot.app (@legal_ieval_const q23.obj q18.obj q24 q44) q49 :); have q51 := (Plot.app
                                                                         (@legal_ieval_const q18.obj q14.obj q19 q44) q50 :); have q52 := (Plot.app (@legal_ieval_const q14.obj q10.obj q15 q44) q51 :); have q53 := (Plot.app
                                                                         (@legal_ieval_const q10.obj q6.obj q11 q44) q52 :); have q54 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q44) q53 :); have q55 := (Plot.app (@legal_entry G q44)
                                                                         (Plot.app (Plot.asLegal q5 q44) q54) :); have q56 := (Plot.app q55 (Plot.app (Plot.asLegal q9 q44) q53) :); have q59 := (fun (q57 : Obj.El q44.obj) => q12 (ieval q15
                                                                         (ieval q19 (ieval q24 (ieval q41 (ieval q45 q57))))) :); have q60 := (@Plot.app _ _ _ _ _ _ _ _ q56 q59 (@plot_proof q44 _ q59) :); have q63 := (fun
                                                                         (q61 : Obj.El q44.obj) => q16 (ieval q19 (ieval q24 (ieval q41 (ieval q45 q61)))) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ q60 q63 (@plot_proof q44 _ q63) :);
                                                                         have q65 := (Plot.app q64 (Plot.app (Plot.asLegal q21 q44) q50) :); have q66 := (Plot.app q65 (Plot.app (Plot.asLegal q43 q44) q48) :); have q67 := (Plot.app
                                                                         (@Integer.legal_add G q44) (Plot.app q66 q47) :); have q68 := (Plot.app q64 (Plot.app (Plot.asLegal q26 q44) q49) :); have q69 := (Plot.app q68 (Plot.app
                                                                         (Plot.asLegal q43 q44) q48) :); (Plot.app q67 (Plot.app q69 q47) :) :); (@plot_fun q40 (fun i => Obj.El (q8 (ieval q11 (ieval q15 (ieval q19 (ieval q24
                                                                         (ieval q41 i))))))) (fun i x => Integer G) q22 q22 (fun i => instLawElInternalSpaceDyn (q8 (ieval q11 (ieval q15 (ieval q19 (ieval q24 (ieval q41 i))))))) (fun i x =>
                                                                         instLawSubtype fun x => x ∈ intRing G) (fun i j => (q20 (ieval q24 (ieval q41 i))).entry (q42 i) j + (q25 (ieval q41 i)).entry (q42 i) j) q70 :) :);
                                                                         have q74 := (@plot_fun q23 (fun i => Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 (ieval q24 i))))))) (fun i x => Obj.El (q8 (ieval q11 (ieval q15 (ieval q19
                                                                         (ieval q24 i))))) → Integer G) q22 q73 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 (ieval q24 i))))))) (fun i x =>
                                                                         instLawForallHom) (fun i i_1 j => (q20 (ieval q24 i)).entry i_1 j + (q25 i).entry i_1 j) q72 :);
                                                                         have q111 : (∀ (q75 : Obj.El q23.obj) (q76 : Probe), Plot fun (i : Obj.El q76.obj) (i_1 : Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 (ieval q24 q75)))))))
                                                                           (j : Obj.El (q8 (ieval q11 (ieval q15 (ieval q19 (ieval q24 q75)))))) => (q20 (ieval q24 q75)).entry i_1 j + (q25 q75).entry i_1 j) := (fun (q75 : Obj.El q23.obj) =>
                                                                         let q80 := (ieval q15 (ieval q19 (ieval q24 q75)) :); let q81 := (q4 (ieval q7 (ieval q11 q80)) :); let q86 := (q8 (ieval q11 q80) :); have q95 := (@instAllLegal _ _ _
                                                                         (q12 q80) (q16 (ieval q19 (ieval q24 q75))) :); have q105 := (q12 q80 :); have q106 := (q16 (ieval q19 (ieval q24 q75)) :); (fun (q76 : Probe) => have q108 := (fun
                                                                         (q77 : Probe) (q78 : Obj.El (Arr q77.obj q76.obj)) (q79 : Obj.El q77.obj → Obj.El q81) (q82 : Plot q79) => have q102 := (fun (q83 : Probe) (q84 : Obj.El
                                                                         (Arr q83.obj q77.obj)) (q85 : Obj.El q83.obj → Obj.El q86) (q87 : Plot q85) => have q88 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q81 q83 :);
                                                                         have q89 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q86 q83 :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app
                                                                         (@legal_entry G q83) q88) q89) (fun (q90 : Obj.El q83.obj) => q12 q80) (@plot_proof q83 _ (fun (q90 : Obj.El q83.obj) => q12 q80)) :); have q93 := (fun
                                                                         (q92 : Obj.El q83.obj) => q16 (ieval q19 (ieval q24 q75)) :); have q94 := (@Plot.app _ _ _ _ _ _ _ _ q91 q93 (@plot_proof q83 _ q93) :); have q96 := (Plot.app q94
                                                                         (@legal_auto _ _ _ q95 (q20 (ieval q24 q75)) q83) :); have q97 := (Plot.app (@legal_ieval_const q83.obj q77.obj q84 q83) (plot_id q83) :); have q98 := (Plot.app q96
                                                                         (Plot.app (Plot.asLegal q82 q83) q97) :); have q99 := (Plot.app (@Integer.legal_add G q83) (Plot.app q98 q87) :); have q100 := (Plot.app q94 (@legal_auto _ _ _ q95
                                                                         (q25 q75) q83) :); have q101 := (Plot.app q100 (Plot.app (Plot.asLegal q82 q83) q97) :); (Plot.app q99 (Plot.app q101 q87) :) :); (@plot_fun q77 (fun i => Obj.El q86)
                                                                         (fun i x => Integer G) q22 q22 (fun i => instLawElInternalSpaceDyn q86) (fun i x => instLawSubtype fun x => x ∈ intRing G) (fun i j => (q20 (ieval q24 q75)).entry
                                                                         (q79 i) j + (q25 q75).entry (q79 i) j) q102 :) :); (@plot_fun q76 (fun i => Obj.El q81) (fun i x => Obj.El q86 → Integer G) q22 q73 (fun i =>
                                                                         instLawElInternalSpaceDyn q81) (fun i x => instLawForallHom) (fun i i_1 j => (q20 (ieval q24 q75)).entry i_1 j + (q25 q75).entry i_1 j) q108 :) :) :);
                                                                         (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q39 q74) q111 (@plot_proof q23 _ q111) :) :); (@plot_fun q18 (fun i => MatZ G (q4 (ieval q7 (ieval q11 (ieval q15
                                                                         (ieval q19 i))))) (q8 (ieval q11 (ieval q15 (ieval q19 i))))) (fun i x => MatZ G (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 i))))) (q8 (ieval q11 (ieval q15
                                                                         (ieval q19 i))))) q22 q22 (fun i => instLawInternalSpaceDyn) (fun i x => instLawInternalSpaceDyn) (fun i B => q20 i + B) q113 :) :); (@plot_fun q14 (fun i => MatZ G
                                                                         (q4 (ieval q7 (ieval q11 (ieval q15 i)))) (q8 (ieval q11 (ieval q15 i)))) (fun i x => MatZ G (q4 (ieval q7 (ieval q11 (ieval q15 i)))) (q8 (ieval q11
                                                                         (ieval q15 i))) → MatZ G (q4 (ieval q7 (ieval q11 (ieval q15 i)))) (q8 (ieval q11 (ieval q15 i)))) q22 q73 (fun i => instLawInternalSpaceDyn) (fun i x =>
                                                                         instLawForallHom) (fun i A B => A + B) q115 :) :); (@plot_fun q10 (fun i => Small G (q8 (ieval q11 i))) (fun i x => MatZ G (q4 (ieval q7 (ieval q11 i))) (q8
                                                                         (ieval q11 i)) → MatZ G (q4 (ieval q7 (ieval q11 i))) (q8 (ieval q11 i)) → MatZ G (q4 (ieval q7 (ieval q11 i))) (q8 (ieval q11 i))) (trivialSpace Unit) q118 (fun i =>
                                                                         instLawTrivialSpaceUnit (Small G (q8 (ieval q11 i)))) (fun i x => instLawForallHom) (fun i [Small G (q8 (ieval q11 i))] A B => A + B) q117 :) :); (@plot_fun q6
                                                                         (fun i => Small G (q4 (ieval q7 i))) (fun i x => [inst : Small G (q8 i)] → MatZ G (q4 (ieval q7 i)) (q8 i) → MatZ G (q4 (ieval q7 i)) (q8 i) → MatZ G (q4 (ieval q7 i))
                                                                         (q8 i)) (trivialSpace Unit) q121 (fun i => instLawTrivialSpaceUnit (Small G (q4 (ieval q7 i)))) (fun i x => instLawForallHom) (fun i [Small G (q4
                                                                         (ieval q7 i))] [Small G (q8 i)] A B => A + B) q120 :) :); (@plot_fun q2 (fun i => Obj) (fun i x => [inst : Small G (q4 i)] → [inst_1 : Small G x] → MatZ G
                                                                         (q4 i) x → MatZ G (q4 i) x → MatZ G (q4 i) x) (internalSpace Dyn) q124 (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom)
                                                                         (fun i J [Small G (q4 i)] [Small G J] A B => A + B) q123 :) :);
                                                                         (@plot_fun q1 (fun i => Obj) (fun i x => (J : Obj) → [inst : Small G x] → [inst_1 : Small G J] → MatZ G x J → MatZ G x J → MatZ G x J) (internalSpace Dyn) (Space.hom
                                                                            (internalSpace Dyn) q124) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i I J [Small G I] [Small G J] A B =>
                                                                            A + B) q126 :))
set_option maxRecDepth 100000 in
theorem legal_neg : Legal
    (fun I J [G.Small I] [G.Small J] (A : G.MatZ I J) => -A) := by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q22 := internalSpace Dyn
                                                                    let q64 := Space.hom q22 q22
                                                                    have q92 := @Subring.instSubringClass (Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
                                                                    have q93 := @SubringClass.toNegMemClass _ _ _ _ q92
                                                                    let q107 := Space.hom (trivialSpace Unit) q64
                                                                    let q110 := Space.hom (trivialSpace Unit) q107
                                                                    exact fun (q1 : Probe) => have q112 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) => have q109 := (fun
                                                                      (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : Obj.El.{3} (Probe.obj q6) → Obj.{0}) (q9 : Plot q8) => have q106 := (fun (q10 : Probe) (q11 : Obj.El
                                                                      (Arr q10.obj q6.obj)) (q12 : ∀ (j : Obj.El q10.obj), Small G (q4 (ieval q7 (ieval q11 j)))) (q13 : Plot q12) => have q104 := (fun (q14 : Probe) (q15 : Obj.El
                                                                      (Arr q14.obj q10.obj)) (q16 : ∀ (j : Obj.El q14.obj), Small G (q8 (ieval q11 (ieval q15 j)))) (q17 : Plot q16) => have q102 := (fun (q18 : Probe) (q19 : Obj.El
                                                                      (Arr q18.obj q14.obj)) (q20 : (j : Obj.El q18.obj) → MatZ G (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 j))))) (q8 (ieval q11 (ieval q15 (ieval q19 j)))))
                                                                      (q21 : Plot q20) => have q23 := (Plot.app (@legal_ieval_const q18.obj q14.obj q19 q18) (plot_id q18) :); have q24 := (Plot.app
                                                                      (@legal_ieval_const q14.obj q10.obj q15 q18) q23 :); have q25 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q18) q24 :); have q26 := (Plot.app
                                                                      (@legal_ieval_const q6.obj q2.obj q7 q18) q25 :); have q27 := (Plot.app (@legal_mk G q18) (Plot.app (Plot.asLegal q5 q18) q26) :); have q28 := (Plot.app q27 (Plot.app
                                                                      (Plot.asLegal q9 q18) q25) :); have q30 := (fun (q29 : Obj.El q18.obj) => q12 (ieval q15 (ieval q19 q29)) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q28 q30
                                                                      (@plot_proof q18 _ q30) :); have q33 := (fun (q32 : Obj.El q18.obj) => q16 (ieval q19 q32) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q31 q33 (@plot_proof q18 _ q33) :);
                                                                      have q63 := (fun (q35 : Probe) (q36 : Obj.El (Arr q35.obj q18.obj)) (q37 : (j : Obj.El q35.obj) → Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19
                                                                      (ieval q36 j))))))) (q38 : Plot q37) => have q61 := (fun (q39 : Probe) (q40 : Obj.El (Arr q39.obj q35.obj)) (q41 : (j : Obj.El q39.obj) → Obj.El (q8 (ieval q11 (ieval q15
                                                                      (ieval q19 (ieval q36 (ieval q40 j))))))) (q42 : Plot q41) => have q43 := (Plot.app (@legal_ieval_const q39.obj q35.obj q40 q39) (plot_id q39) :); have q44 := (Plot.app
                                                                      (@legal_ieval_const q35.obj q18.obj q36 q39) q43 :); have q45 := (Plot.app (@legal_ieval_const q18.obj q14.obj q19 q39) q44 :); have q46 := (Plot.app
                                                                      (@legal_ieval_const q14.obj q10.obj q15 q39) q45 :); have q47 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q39) q46 :); have q48 := (Plot.app
                                                                      (@legal_ieval_const q6.obj q2.obj q7 q39) q47 :); have q49 := (Plot.app (@legal_entry G q39) (Plot.app (Plot.asLegal q5 q39) q48) :); have q50 := (Plot.app q49 (Plot.app
                                                                      (Plot.asLegal q9 q39) q47) :); have q53 := (fun (q51 : Obj.El q39.obj) => q12 (ieval q15 (ieval q19 (ieval q36 (ieval q40 q51)))) :);
                                                                      have q54 := (@Plot.app _ _ _ _ _ _ _ _ q50 q53 (@plot_proof q39 _ q53) :); have q56 := (fun (q55 : Obj.El q39.obj) => q16 (ieval q19 (ieval q36 (ieval q40 q55))) :);
                                                                      have q57 := (@Plot.app _ _ _ _ _ _ _ _ q54 q56 (@plot_proof q39 _ q56) :); have q58 := (Plot.app q57 (Plot.app (Plot.asLegal q21 q39) q44) :); have q59 := (Plot.app q58
                                                                      (Plot.app (Plot.asLegal q38 q39) q43) :); (Plot.app (@Integer.legal_neg G q39) (Plot.app q59 q42) :) :); (@plot_fun q35 (fun i => Obj.El (q8 (ieval q11 (ieval q15
                                                                      (ieval q19 (ieval q36 i)))))) (fun i x => Integer G) q22 q22 (fun i => instLawElInternalSpaceDyn (q8 (ieval q11 (ieval q15 (ieval q19 (ieval q36 i)))))) (fun i x =>
                                                                      instLawSubtype fun x => x ∈ intRing G) (fun i j => -(q20 (ieval q36 i)).entry (q37 i) j) q61 :) :); have q65 := (@plot_fun q18 (fun i => Obj.El (q4 (ieval q7 (ieval q11
                                                                      (ieval q15 (ieval q19 i)))))) (fun i x => Obj.El (q8 (ieval q11 (ieval q15 (ieval q19 i)))) → Integer G) q22 q64 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7
                                                                      (ieval q11 (ieval q15 (ieval q19 i)))))) (fun i x => instLawForallHom) (fun i i_1 j => -(q20 i).entry i_1 j) q63 :);
                                                                      have q100 : (∀ (q66 : Obj.El q18.obj) (q67 : Probe), Plot fun (i : Obj.El q67.obj) (i_1 : Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 q66)))))) (j : Obj.El (q8
                                                                        (ieval q11 (ieval q15 (ieval q19 q66))))) => -(q20 q66).entry i_1 j) := (fun (q66 : Obj.El q18.obj) => let q71 := (q4 (ieval q7 (ieval q11 (ieval q15
                                                                      (ieval q19 q66)))) :); let q76 := (q8 (ieval q11 (ieval q15 (ieval q19 q66))) :); have q86 := (@instAllLegal _ _ _ (q12 (ieval q15 (ieval q19 q66))) (q16
                                                                      (ieval q19 q66)) :); have q94 := (q12 (ieval q15 (ieval q19 q66)) :); have q95 := (q16 (ieval q19 q66) :); (fun (q67 : Probe) => have q97 := (fun (q68 : Probe)
                                                                      (q69 : Obj.El (Arr q68.obj q67.obj)) (q70 : Obj.El q68.obj → Obj.El q71) (q72 : Plot q70) => have q91 := (fun (q73 : Probe) (q74 : Obj.El (Arr q73.obj q68.obj))
                                                                      (q75 : Obj.El q73.obj → Obj.El q76) (q77 : Plot q75) => have q78 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q71 q73 :);
                                                                      have q79 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q76 q73 :); have q81 := (fun (q80 : Obj.El q73.obj) => q12 (ieval q15 (ieval q19 q66)) :);
                                                                      have q82 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (@legal_entry G q73) q78) q79) q81 (@plot_proof q73 _ q81) :); have q84 := (fun (q83 : Obj.El q73.obj) => q16
                                                                      (ieval q19 q66) :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ q82 q84 (@plot_proof q73 _ q84) :); have q87 := (Plot.app q85 (@legal_auto _ _ _ q86 (q20 q66) q73) :);
                                                                      have q88 := (Plot.app (@legal_ieval_const q73.obj q68.obj q74 q73) (plot_id q73) :); have q89 := (Plot.app q87 (Plot.app (Plot.asLegal q72 q73) q88) :); (Plot.app
                                                                      (@Integer.legal_neg G q73) (Plot.app q89 q77) :) :); (@plot_fun q68 (fun i => Obj.El q76) (fun i x => Integer G) q22 q22 (fun i => instLawElInternalSpaceDyn q76)
                                                                      (fun i x => instLawSubtype fun x => x ∈ intRing G) (fun i j => -(q20 q66).entry (q70 i) j) q91 :) :); (@plot_fun q67 (fun i => Obj.El q71) (fun i x =>
                                                                      Obj.El q76 → Integer G) q22 q64 (fun i => instLawElInternalSpaceDyn q71) (fun i x => instLawForallHom) (fun i i_1 j => -(q20 q66).entry i_1 j) q97 :) :) :);
                                                                      (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q34 q65) q100 (@plot_proof q18 _ q100) :) :); (@plot_fun q14 (fun i => MatZ G (q4 (ieval q7 (ieval q11 (ieval q15 i)))) (q8
                                                                      (ieval q11 (ieval q15 i)))) (fun i x => MatZ G (q4 (ieval q7 (ieval q11 (ieval q15 i)))) (q8 (ieval q11 (ieval q15 i)))) q22 q22 (fun i => instLawInternalSpaceDyn)
                                                                      (fun i x => instLawInternalSpaceDyn) (fun i A => -A) q102 :) :); (@plot_fun q10 (fun i => Small G (q8 (ieval q11 i))) (fun i x => MatZ G (q4 (ieval q7 (ieval q11 i))) (q8
                                                                      (ieval q11 i)) → MatZ G (q4 (ieval q7 (ieval q11 i))) (q8 (ieval q11 i))) (trivialSpace Unit) q64 (fun i => instLawTrivialSpaceUnit (Small G (q8 (ieval q11 i))))
                                                                      (fun i x => instLawForallHom) (fun i [Small G (q8 (ieval q11 i))] A => -A) q104 :) :); (@plot_fun q6 (fun i => Small G (q4 (ieval q7 i))) (fun i x => [inst : Small G
                                                                      (q8 i)] → MatZ G (q4 (ieval q7 i)) (q8 i) → MatZ G (q4 (ieval q7 i)) (q8 i)) (trivialSpace Unit) q107 (fun i => instLawTrivialSpaceUnit (Small G (q4 (ieval q7 i))))
                                                                      (fun i x => instLawForallHom) (fun i [Small G (q4 (ieval q7 i))] [Small G (q8 i)] A => -A) q106 :) :); (@plot_fun q2 (fun i => Obj) (fun i x => [inst : Small G
                                                                      (q4 i)] → [inst_1 : Small G x] → MatZ G (q4 i) x → MatZ G (q4 i) x) (internalSpace Dyn) q110 (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x =>
                                                                      instLawForallHom) (fun i J [Small G (q4 i)] [Small G J] A => -A) q109 :) :);
                                                                      (@plot_fun q1 (fun i => Obj) (fun i x => (J : Obj) → [inst : Small G x] → [inst_1 : Small G J] → MatZ G x J → MatZ G x J) (internalSpace Dyn) (Space.hom
                                                                         (internalSpace Dyn) q110) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i I J [Small G I] [Small G J] A =>
                                                                         -A) q112 :))

@[simp] theorem zero_entry (i j) : (0 : G.MatZ I J) i j = 0 := rfl
@[simp] theorem add_entry (A B : G.MatZ I J) (i j) : (A+B) i j = A i j + B i j := rfl
@[simp] theorem neg_entry (A : G.MatZ I J) (i j) : (-A) i j = -A i j := rfl

theorem eq_of_entries {A B : G.MatZ I J} (h : ∀ i j, A i j = B i j) : A = B :=
  MatZ.ext (funext fun i => funext fun j => h i j)

instance : AddCommGroup (G.MatZ I J) where
  add_assoc _ _ _ := eq_of_entries fun _ _ => add_assoc _ _ _
  add_comm _ _ := eq_of_entries fun _ _ => add_comm _ _
  add_zero _ := eq_of_entries fun _ _ => add_zero _
  zero_add _ := eq_of_entries fun _ _ => zero_add _
  neg_add_cancel _ := eq_of_entries fun _ _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem legal_sub : Legal
    (fun I J [G.Small I] [G.Small J] (A B : G.MatZ I J) => A-B) := by
  simp only [sub_eq_add_neg]; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun fun J_5 r_4 x_5 a_5 => Plot.app
    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_add J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
    (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5)
    (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 i)))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app
    (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_neg J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
    (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5)
    (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 i)))) a_5)

@[simp] theorem sub_entry (A B : G.MatZ I J) (i j) : (A-B) i j = A i j - B i j := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; rfl

def comp (A : G.MatZ I J) (B : G.MatZ J K) : G.MatZ I K :=
  ⟨fun i k => Integer.sum (fun j => A i j * B j k), by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2 qi3
                                                        let q6 := internalSpace Dyn
                                                        have q37 := @Subring.instSubringClass (Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
                                                        have q38 := @SubringClass.toSubsemiringClass _ _ _ _ q37
                                                        exact fun (q1 : Probe) => have q42 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El I) (q5 : Plot q4) => have q40 := (fun (q7 : Probe) (q8 : Obj.El
                                                          (Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → Obj.El K) (q10 : Plot q9) => have q11 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) J q7 :);
                                                          have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Integer.legal_sum G q7) q11) (fun (q12 : Obj.El q7.obj) => qi2) (plot_proof (fun (q12 : Obj.El q7.obj) => qi2)) :);
                                                          have q36 := (fun (q14 : Probe) (q15 : Obj.El (Arr q14.obj q7.obj)) (q16 : Obj.El q14.obj → Obj.El J) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (instAllLegalEl
                                                          (GermKit.U.standard Type)) I q14 :); have q19 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) J q14 :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app
                                                          (@legal_entry G q14) q18) q19) (fun (q20 : Obj.El q14.obj) => qi1) (plot_proof (fun (q20 : Obj.El q14.obj) => qi1)) :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ q21 (fun
                                                          (q22 : Obj.El q14.obj) => qi2) (plot_proof (fun (q22 : Obj.El q14.obj) => qi2)) :); have q24 := (@legal_auto _ _ _ (@instAllLegal _ _ _ qi1 qi2) A q14 :); have q25 := (Plot.app
                                                          (@legal_ieval_const q14.obj q7.obj q15 q14) (plot_id q14) :); have q26 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q14) q25 :); have q27 := (Plot.app (Plot.app q23 q24)
                                                          (Plot.app (Plot.asLegal q5 q14) q26) :); have q28 := (Plot.app (@Integer.legal_mul G q14) (Plot.app q27 q17) :); have q29 := (@legal_auto _ _ _ (instAllLegalEl
                                                          (GermKit.U.standard Type)) K q14 :); have q30 := (Plot.app (@Plot.app q14 _ _ _ _ _ _ _ (@legal_entry G q14) _ q19) q29 :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q30 (fun
                                                          (q22 : Obj.El q14.obj) => qi2) (plot_proof (fun (q22 : Obj.El q14.obj) => qi2)) :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ q31 (fun (q32 : Obj.El q14.obj) => qi3) (plot_proof (fun
                                                          (q32 : Obj.El q14.obj) => qi3)) :); have q34 := (@legal_auto _ _ _ (@instAllLegal _ _ _ qi2 qi3) B q14 :); have q35 := (Plot.app (Plot.app (Plot.app q33 q34) q17) (Plot.app
                                                          (Plot.asLegal q10 q14) q25) :); (Plot.app q28 q35 :) :); have q39 := (@plot_fun q7 (fun i => Obj.El J) (fun i x => Integer G) q6 q6 (fun i => instLawElInternalSpaceDyn J) (fun i x =>
                                                          instLawSubtype fun x => x ∈ intRing G) (fun i j => A.entry (q4 (ieval q8 i)) j * B.entry j (q9 i)) q36 :); (Plot.app q13 q39 :) :); (@plot_fun q2 (fun i => Obj.El K) (fun i x =>
                                                          Integer G) q6 q6 (fun i => instLawElInternalSpaceDyn K) (fun i x => instLawSubtype fun x => x ∈ intRing G) (fun i k => Integer.sum fun j => A.entry (q4 i) j * B.entry j k) q40 :) :);
                                                          (@plot_fun q1 (fun i => Obj.El I) (fun i x => Obj.El K → Integer G) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i i_1 k =>
                                                             Integer.sum fun j => A.entry i_1 j * B.entry j k) q42 :))⟩

theorem comp_entry (A : G.MatZ I J) (B : G.MatZ J K) (i k) :
    A.comp B i k = Integer.sum (fun j => A i j * B j k) := rfl

set_option maxRecDepth 100000 in
theorem legal_comp : Legal (@comp G) := by unfold comp; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q6 := internalSpace Dyn
                                                                  let q19 := trivialSpace Unit
                                                                  let q32 := internalSpace Dyn
                                                                  let q110 := fun x => x ∈ intRing G
                                                                  let q115 := Space.hom q32 q32
                                                                  have q165 := @Subring.instSubringClass (Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
                                                                  have q166 := @SubringClass.toSubsemiringClass _ _ _ _ q165
                                                                  have q232 := fun {q179 : Obj} {q180 : Obj} {q181 : Obj} [q182 : Small G q179] [q183 : Small G q180] [q184 : Small G q181] (q185 : MatZ G q179 q180) (q186 : MatZ G q180 q181)
                                                                    (q187 : Probe) => have q230 := (fun (q188 : Probe) (q189 : Obj.El (Arr q188.obj q187.obj)) (q190 : Obj.El q188.obj → Obj.El q179) (q191 : Plot q190) => have q228 := (fun
                                                                    (q192 : Probe) (q193 : Obj.El (Arr q192.obj q188.obj)) (q194 : Obj.El q192.obj → Obj.El q181) (q195 : Plot q194) => have q196 := (@legal_auto _ _ _ (instAllLegalEl
                                                                    (GermKit.U.standard Type)) q180 q192 :); have q198 := (plot_proof (fun (q197 : Obj.El q192.obj) => q183) :); have q199 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                    (@Integer.legal_sum G q192) q196) (fun (q197 : Obj.El q192.obj) => q183) q198 :); have q226 := (fun (q200 : Probe) (q201 : Obj.El (Arr q200.obj q192.obj))
                                                                    (q202 : Obj.El q200.obj → Obj.El q180) (q203 : Plot q202) => have q204 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q179 q200 :);
                                                                    have q205 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q180 q200 :); have q206 := (Plot.app (Plot.app (@legal_entry G q200) q204) q205 :);
                                                                    have q208 := (plot_proof (fun (q207 : Obj.El q200.obj) => q182) :); have q209 := (@Plot.app _ _ _ _ _ _ _ _ q206 (fun (q207 : Obj.El q200.obj) => q182) q208 :);
                                                                    have q211 := (plot_proof (fun (q210 : Obj.El q200.obj) => q183) :); have q212 := (@Plot.app _ _ _ _ _ _ _ _ q209 (fun (q210 : Obj.El q200.obj) => q183) q211 :);
                                                                    have q213 := (@legal_auto _ _ _ (@instAllLegal _ _ _ q182 q183) q185 q200 :); have q214 := (Plot.app (@legal_ieval_const q200.obj q192.obj q201 q200) (plot_id q200) :);
                                                                    have q215 := (Plot.app (@legal_ieval_const q192.obj q188.obj q193 q200) q214 :); have q216 := (Plot.app (Plot.app q212 q213) (Plot.app (Plot.asLegal q191 q200) q215) :);
                                                                    have q217 := (Plot.app (@Integer.legal_mul G q200) (Plot.app q216 q203) :); have q218 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q181 q200 :);
                                                                    have q219 := (Plot.app (@Plot.app q200 _ _ q6 _ _ _ _ (@legal_entry G q200) _ q205) q218 :); have q220 := (@Plot.app _ _ _ _ _ _ _ _ q219 (fun (q210 : Obj.El q200.obj) =>
                                                                    q183) q211 :); have q222 := (plot_proof (fun (q221 : Obj.El q200.obj) => q184) :); have q223 := (@Plot.app _ _ _ _ _ _ _ _ q220 (fun (q221 : Obj.El q200.obj) =>
                                                                    q184) q222 :); have q224 := (@legal_auto _ _ _ (@instAllLegal _ _ _ q183 q184) q186 q200 :); have q225 := (Plot.app (Plot.app (Plot.app q223 q224) q203) (Plot.app
                                                                    (Plot.asLegal q195 q200) q214) :); (Plot.app q217 q225 :) :); have q227 := (@plot_fun q192 (fun i => Obj.El q180) (fun i x => Integer G) q32 q32 (fun i =>
                                                                    instLawElInternalSpaceDyn q180) (fun i x => instLawSubtype q110) (fun i j => q185.entry (q190 (ieval q193 i)) j * q186.entry j (q194 i)) q226 :); (Plot.app q199 q227 :) :);
                                                                    (@plot_fun q188 (fun i => Obj.El q181) (fun i x => Integer G) q32 q32 (fun i => instLawElInternalSpaceDyn q181) (fun i x => instLawSubtype q110) (fun i k => Integer.sum
                                                                    fun j => q185.entry (q190 i) j * q186.entry j k) q228 :) :);
                                                                    (@plot_fun q187 (fun i => Obj.El q179) (fun i x => Obj.El q181 → Integer G) q32 q115 (fun i => instLawElInternalSpaceDyn q179) (fun i x => instLawForallHom) (fun i i_1 k =>
                                                                       Integer.sum fun j => q185.entry i_1 j * q186.entry j k) q230 :)
                                                                  let q237 := Space.hom q32 q115
                                                                  let q240 := Space.hom q19 q237
                                                                  let q243 := Space.hom q19 q240
                                                                  let q246 := Space.hom q19 q243
                                                                  let q249 := Space.hom q6 q246
                                                                  exact fun (q1 : Probe) => have q251 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) => have q248 := (fun
                                                                    (q7 : Probe) (q8 : Obj.El (Arr q7.obj q2.obj)) (q9 : Obj.El.{3} (Probe.obj q7) → Obj.{0}) (q10 : Plot q9) => have q245 := (fun (q11 : Probe) (q12 : Obj.El
                                                                    (Arr q11.obj q7.obj)) (q13 : Obj.El.{3} (Probe.obj q11) → Obj.{0}) (q14 : Plot q13) => have q242 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q11.obj))
                                                                    (q17 : ∀ (j : Obj.El q15.obj), Small G (q4 (ieval q8 (ieval q12 (ieval q16 j))))) (q18 : Plot q17) => have q239 := (fun (q20 : Probe) (q21 : Obj.El (Arr q20.obj q15.obj))
                                                                    (q22 : ∀ (j : Obj.El q20.obj), Small G (q9 (ieval q12 (ieval q16 (ieval q21 j))))) (q23 : Plot q22) => have q236 := (fun (q24 : Probe) (q25 : Obj.El (Arr q24.obj q20.obj))
                                                                    (q26 : ∀ (j : Obj.El q24.obj), Small G (q13 (ieval q16 (ieval q21 (ieval q25 j))))) (q27 : Plot q26) => have q234 := (fun (q28 : Probe) (q29 : Obj.El (Arr q28.obj q24.obj))
                                                                    (q30 : (j : Obj.El q28.obj) → MatZ G (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 j))))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25
                                                                    (ieval q29 j))))))) (q31 : Plot q30) => have q178 := (fun (q33 : Probe) (q34 : Obj.El (Arr q33.obj q28.obj)) (q35 : (j : Obj.El q33.obj) → MatZ G (q9 (ieval q12 (ieval q16
                                                                    (ieval q21 (ieval q25 (ieval q29 (ieval q34 j))))))) (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 (ieval q34 j))))))) (q36 : Plot q35) => have q37 := (Plot.app
                                                                    (@legal_ieval_const q33.obj q28.obj q34 q33) (plot_id q33) :); have q38 := (Plot.app (@legal_ieval_const q28.obj q24.obj q29 q33) q37 :); have q39 := (Plot.app
                                                                    (@legal_ieval_const q24.obj q20.obj q25 q33) q38 :); have q40 := (Plot.app (@legal_ieval_const q20.obj q15.obj q21 q33) q39 :); have q41 := (Plot.app
                                                                    (@legal_ieval_const q15.obj q11.obj q16 q33) q40 :); have q42 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q33) q41 :); have q43 := (Plot.app
                                                                    (@legal_ieval_const q7.obj q2.obj q8 q33) q42 :); have q44 := (Plot.app (@legal_mk G q33) (Plot.app (Plot.asLegal q5 q33) q43) :); have q45 := (Plot.app q44 (Plot.app
                                                                    (Plot.asLegal q14 q33) q41) :); have q48 := (fun (q46 : Obj.El q33.obj) => q17 (ieval q21 (ieval q25 (ieval q29 (ieval q34 q46)))) :);
                                                                    have q49 := (@Plot.app _ _ _ _ _ _ _ _ q45 q48 (@plot_proof q33 _ q48) :); have q51 := (fun (q50 : Obj.El q33.obj) => q26 (ieval q29 (ieval q34 q50)) :);
                                                                    have q52 := (@Plot.app _ _ _ _ _ _ _ _ q49 q51 (@plot_proof q33 _ q51) :); have q114 := (fun (q53 : Probe) (q54 : Obj.El (Arr q53.obj q33.obj))
                                                                    (q55 : (j : Obj.El q53.obj) → Obj.El (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 (ieval q34 (ieval q54 j)))))))))) (q56 : Plot q55) =>
                                                                    have q112 := (fun (q57 : Probe) (q58 : Obj.El (Arr q57.obj q53.obj)) (q59 : (j : Obj.El q57.obj) → Obj.El (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 (ieval q34
                                                                    (ieval q54 (ieval q58 j))))))))) (q60 : Plot q59) => have q61 := (Plot.app (@legal_ieval_const q57.obj q53.obj q58 q57) (plot_id q57) :); have q62 := (Plot.app
                                                                    (@legal_ieval_const q53.obj q33.obj q54 q57) q61 :); have q63 := (Plot.app (@legal_ieval_const q33.obj q28.obj q34 q57) q62 :); have q64 := (Plot.app
                                                                    (@legal_ieval_const q28.obj q24.obj q29 q57) q63 :); have q65 := (Plot.app (@legal_ieval_const q24.obj q20.obj q25 q57) q64 :); have q66 := (Plot.app
                                                                    (@legal_ieval_const q20.obj q15.obj q21 q57) q65 :); have q67 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q57) q66 :); have q68 := (Plot.app
                                                                    (@legal_ieval_const q11.obj q7.obj q12 q57) q67 :); have q69 := (Plot.app (@Integer.legal_sum G q57) (Plot.app (Plot.asLegal q10 q57) q68) :); have q72 := (fun
                                                                    (q70 : Obj.El q57.obj) => q22 (ieval q25 (ieval q29 (ieval q34 (ieval q54 (ieval q58 q70))))) :); have q73 := (@Plot.app _ _ _ _ _ _ _ _ q69 q72 (@plot_proof q57 _ q72) :);
                                                                    have q109 := (fun (q74 : Probe) (q75 : Obj.El (Arr q74.obj q57.obj)) (q76 : (j : Obj.El q74.obj) → Obj.El (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29
                                                                    (ieval q34 (ieval q54 (ieval q58 (ieval q75 j))))))))))) (q77 : Plot q76) => have q78 := (Plot.app (@legal_ieval_const q74.obj q57.obj q75 q74) (plot_id q74) :);
                                                                    have q79 := (Plot.app (@legal_ieval_const q57.obj q53.obj q58 q74) q78 :); have q80 := (Plot.app (@legal_ieval_const q53.obj q33.obj q54 q74) q79 :); have q81 := (Plot.app
                                                                    (@legal_ieval_const q33.obj q28.obj q34 q74) q80 :); have q82 := (Plot.app (@legal_ieval_const q28.obj q24.obj q29 q74) q81 :); have q83 := (Plot.app
                                                                    (@legal_ieval_const q24.obj q20.obj q25 q74) q82 :); have q84 := (Plot.app (@legal_ieval_const q20.obj q15.obj q21 q74) q83 :); have q85 := (Plot.app
                                                                    (@legal_ieval_const q15.obj q11.obj q16 q74) q84 :); have q86 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q74) q85 :); have q87 := (Plot.app
                                                                    (@legal_ieval_const q7.obj q2.obj q8 q74) q86 :); have q88 := (Plot.app (@legal_entry G q74) (Plot.app (Plot.asLegal q5 q74) q87) :); have q89 := (Plot.app q88 (Plot.app
                                                                    (Plot.asLegal q10 q74) q86) :); have q92 := (fun (q90 : Obj.El q74.obj) => q17 (ieval q21 (ieval q25 (ieval q29 (ieval q34 (ieval q54 (ieval q58 (ieval q75 q90))))))) :);
                                                                    have q93 := (@Plot.app _ _ _ _ _ _ _ _ q89 q92 (@plot_proof q74 _ q92) :); have q96 := (fun (q94 : Obj.El q74.obj) => q22 (ieval q25 (ieval q29 (ieval q34 (ieval q54
                                                                    (ieval q58 (ieval q75 q94)))))) :); have q97 := (@Plot.app _ _ _ _ _ _ _ _ q93 q96 (@plot_proof q74 _ q96) :); have q98 := (Plot.app q97 (Plot.app
                                                                    (Plot.asLegal q31 q74) q81) :); have q99 := (Plot.app q98 (Plot.app (Plot.asLegal q56 q74) q79) :); have q100 := (Plot.app (@Integer.legal_mul G q74) (Plot.app q99 q77) :);
                                                                    have q101 := (Plot.app (@Plot.app q74 _ _ q6 _ _ _ _ (@legal_entry G q74) _ (Plot.app (Plot.asLegal q10 q74) q86)) (Plot.app (Plot.asLegal q14 q74) q85) :);
                                                                    have q102 := (@Plot.app _ _ _ _ _ _ _ _ q101 q96 (@plot_proof q74 _ q96) :); have q105 := (fun (q103 : Obj.El q74.obj) => q26 (ieval q29 (ieval q34 (ieval q54 (ieval q58
                                                                    (ieval q75 q103))))) :); have q106 := (@Plot.app _ _ _ _ _ _ _ _ q102 q105 (@plot_proof q74 _ q105) :); have q107 := (Plot.app q106 (Plot.app
                                                                    (Plot.asLegal q36 q74) q80) :); have q108 := (Plot.app (Plot.app q107 q77) (Plot.app (Plot.asLegal q60 q74) q78) :); (Plot.app q100 q108 :) :); have q111 := (@plot_fun q57
                                                                    (fun i => Obj.El (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 (ieval q34 (ieval q54 (ieval q58 i)))))))))) (fun i x => Integer G) q32 q32 (fun i =>
                                                                    instLawElInternalSpaceDyn (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 (ieval q34 (ieval q54 (ieval q58 i)))))))))) (fun i x => instLawSubtype q110)
                                                                    (fun i j => (q30 (ieval q34 (ieval q54 (ieval q58 i)))).entry (q55 (ieval q58 i)) j * (q35 (ieval q54 (ieval q58 i))).entry j (q59 i)) q109 :); (Plot.app q73 q111 :) :);
                                                                    (@plot_fun q53 (fun i => Obj.El (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 (ieval q34 (ieval q54 i)))))))) (fun i x => Integer G) q32 q32 (fun i =>
                                                                    instLawElInternalSpaceDyn (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 (ieval q34 (ieval q54 i)))))))) (fun i x => instLawSubtype q110) (fun i k => Integer.sum fun j =>
                                                                    (q30 (ieval q34 (ieval q54 i))).entry (q55 i) j * (q35 (ieval q54 i)).entry j k) q112 :) :); have q116 := (@plot_fun q33 (fun i => Obj.El (q4 (ieval q8 (ieval q12
                                                                    (ieval q16 (ieval q21 (ieval q25 (ieval q29 (ieval q34 i))))))))) (fun i x => Obj.El (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29
                                                                    (ieval q34 i)))))) → Integer G) q32 q115 (fun i => instLawElInternalSpaceDyn (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 (ieval q34 i)))))))))
                                                                    (fun i x => instLawForallHom) (fun i i_1 k => Integer.sum fun j => (q30 (ieval q34 i)).entry i_1 j * (q35 i).entry j k) q114 :);
                                                                    have q176 : (∀ (q117 : Obj.El q33.obj) (q118 : Probe), Plot fun (i : Obj.El q118.obj) (i_1 : Obj.El (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29
                                                                      (ieval q34 q117))))))))) (k : Obj.El (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 (ieval q34 q117))))))) => Integer.sum fun (j : Obj.El (q9 (ieval q12 (ieval q16
                                                                      (ieval q21 (ieval q25 (ieval q29 (ieval q34 q117)))))))) => (q30 (ieval q34 q117)).entry i_1 j * (q35 q117).entry j k) := (fun (q117 : Obj.El q33.obj) =>
                                                                    let q122 := (ieval q34 q117 :); let q123 := (ieval q25 (ieval q29 q122) :); let q124 := (ieval q16 (ieval q21 q123) :); let q125 := (ieval q12 q124 :); let q126 := (q4
                                                                    (ieval q8 q125) :); let q131 := (q13 q124 :); let q133 := (q9 q125 :); have q149 := (@instAllLegal _ _ _ (q17 (ieval q21 q123)) (q22 q123) :);
                                                                    have q161 := (@instAllLegal _ _ _ (q22 q123) (q26 (ieval q29 q122)) :); have q167 := (q17 (ieval q21 q123) :); have q168 := (q22 q123 :); have q169 := (q26
                                                                    (ieval q29 q122) :); (fun (q118 : Probe) => have q173 := (fun (q119 : Probe) (q120 : Obj.El (Arr q119.obj q118.obj)) (q121 : Obj.El q119.obj → Obj.El q126)
                                                                    (q127 : Plot q121) => have q171 := (fun (q128 : Probe) (q129 : Obj.El (Arr q128.obj q119.obj)) (q130 : Obj.El q128.obj → Obj.El q131) (q132 : Plot q130) =>
                                                                    have q134 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q133 q128 :); have q136 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Integer.legal_sum G q128) q134)
                                                                    (fun (q135 : Obj.El q128.obj) => q22 q123) (@plot_proof q128 _ (fun (q135 : Obj.El q128.obj) => q22 q123)) :); have q164 := (fun (q137 : Probe) (q138 : Obj.El
                                                                    (Arr q137.obj q128.obj)) (q139 : Obj.El q137.obj → Obj.El q133) (q140 : Plot q139) => have q141 := (@legal_auto _ _ _ (instAllLegalEl
                                                                    (GermKit.U.standard Type)) q126 q137 :); have q142 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q133 q137 :); have q143 := (Plot.app (Plot.app
                                                                    (@legal_entry G q137) q141) q142 :); have q145 := (fun (q144 : Obj.El q137.obj) => q17 (ieval q21 q123) :); have q146 := (@Plot.app _ _ _ _ _ _ _ _ q143 q145
                                                                    (@plot_proof q137 _ q145) :); have q148 := (@Plot.app _ _ _ _ _ _ _ _ q146 (fun (q147 : Obj.El q137.obj) => q22 q123) (@plot_proof q137 _ (fun (q147 : Obj.El q137.obj) =>
                                                                    q22 q123)) :); have q150 := (Plot.app q148 (@legal_auto _ _ _ q149 (q30 q122) q137) :); have q151 := (Plot.app (@legal_ieval_const q137.obj q128.obj q138 q137)
                                                                    (plot_id q137) :); have q152 := (Plot.app (@legal_ieval_const q128.obj q119.obj q129 q137) q151 :); have q153 := (Plot.app q150 (Plot.app (Plot.asLegal q127 q137) q152) :);
                                                                    have q154 := (Plot.app (@Integer.legal_mul G q137) (Plot.app q153 q140) :); have q155 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q131 q137 :);
                                                                    have q156 := (Plot.app (@Plot.app q137 _ _ q6 _ _ _ _ (@legal_entry G q137) _ q142) q155 :); have q157 := (@Plot.app _ _ _ _ _ _ _ _ q156 (fun (q147 : Obj.El q137.obj) =>
                                                                    q22 q123) (@plot_proof q137 _ (fun (q147 : Obj.El q137.obj) => q22 q123)) :); have q159 := (fun (q158 : Obj.El q137.obj) => q26 (ieval q29 q122) :);
                                                                    have q160 := (@Plot.app _ _ _ _ _ _ _ _ q157 q159 (@plot_proof q137 _ q159) :); have q162 := (Plot.app q160 (@legal_auto _ _ _ q161 (q35 q117) q137) :);
                                                                    have q163 := (Plot.app (Plot.app q162 q140) (Plot.app (Plot.asLegal q132 q137) q151) :); (Plot.app q154 q163 :) :); have q170 := (@plot_fun q128 (fun i => Obj.El q133)
                                                                    (fun i x => Integer G) q32 q32 (fun i => instLawElInternalSpaceDyn q133) (fun i x => instLawSubtype q110) (fun i j => (q30 q122).entry (q121
                                                                    (ieval q129 i)) j * (q35 q117).entry j (q130 i)) q164 :); (Plot.app q136 q170 :) :); (@plot_fun q119 (fun i => Obj.El q131) (fun i x => Integer G) q32 q32 (fun i =>
                                                                    instLawElInternalSpaceDyn q131) (fun i x => instLawSubtype q110) (fun i k => Integer.sum fun j => (q30 q122).entry (q121 i) j * (q35 q117).entry j k) q171 :) :);
                                                                    (@plot_fun q118 (fun i => Obj.El q126) (fun i x => Obj.El q131 → Integer G) q32 q115 (fun i => instLawElInternalSpaceDyn q126) (fun i x => instLawForallHom) (fun i i_1 k =>
                                                                    Integer.sum fun j => (q30 q122).entry i_1 j * (q35 q117).entry j k) q173 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q52 q116) q176 (@plot_proof q33 _ q176) :) :);
                                                                    (@plot_fun q28 (fun i => MatZ G (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i)))))) (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i)))))) (fun i x =>
                                                                    MatZ G (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i))))))) (q13 (ieval q16 (ieval q21 (ieval q25 (ieval q29 i)))))) q32 q32 (fun i =>
                                                                    instLawInternalSpaceDyn) (fun i x => instLawInternalSpaceDyn) (fun i B =>
                                                                    { entry := fun i_1 k => Integer.sum fun j => (q30 i).entry i_1 j * B.entry j k, legal := q232 (q30 i) B }) q178 :) :); (@plot_fun q24 (fun i => MatZ G (q4 (ieval q8
                                                                    (ieval q12 (ieval q16 (ieval q21 (ieval q25 i)))))) (q9 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i)))))) (fun i x => MatZ G (q9 (ieval q12 (ieval q16 (ieval q21
                                                                    (ieval q25 i))))) (q13 (ieval q16 (ieval q21 (ieval q25 i)))) → MatZ G (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 (ieval q25 i)))))) (q13 (ieval q16 (ieval q21
                                                                    (ieval q25 i))))) q32 q115 (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i A B =>
                                                                    { entry := fun i_1 k => Integer.sum fun j => A.entry i_1 j * B.entry j k, legal := q232 A B }) q234 :) :); (@plot_fun q20 (fun i => Small G (q13 (ieval q16 (ieval q21 i))))
                                                                    (fun i x => MatZ G (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 i))))) (q9 (ieval q12 (ieval q16 (ieval q21 i)))) → MatZ G (q9 (ieval q12 (ieval q16 (ieval q21 i)))) (q13
                                                                    (ieval q16 (ieval q21 i))) → MatZ G (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q21 i))))) (q13 (ieval q16 (ieval q21 i)))) q19 q237 (fun i => instLawTrivialSpaceUnit
                                                                    (Small G (q13 (ieval q16 (ieval q21 i))))) (fun i x => instLawForallHom) (fun i [Small G (q13 (ieval q16 (ieval q21 i)))] A B =>
                                                                    { entry := fun i_1 k => Integer.sum fun j => A.entry i_1 j * B.entry j k, legal := q232 A B }) q236 :) :); (@plot_fun q15 (fun i => Small G (q9 (ieval q12 (ieval q16 i))))
                                                                    (fun i x => [inst : Small G (q13 (ieval q16 i))] → MatZ G (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) → MatZ G (q9 (ieval q12 (ieval q16 i)))
                                                                    (q13 (ieval q16 i)) → MatZ G (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q13 (ieval q16 i))) q19 q240 (fun i => instLawTrivialSpaceUnit (Small G (q9 (ieval q12
                                                                    (ieval q16 i))))) (fun i x => instLawForallHom) (fun i [Small G (q9 (ieval q12 (ieval q16 i)))] [Small G (q13 (ieval q16 i))] A B =>
                                                                    { entry := fun i_1 k => Integer.sum fun j => A.entry i_1 j * B.entry j k, legal := q232 A B }) q239 :) :); (@plot_fun q11 (fun i => Small G (q4 (ieval q8 (ieval q12 i))))
                                                                    (fun i x => [inst : Small G (q9 (ieval q12 i))] → [inst_1 : Small G (q13 i)] → MatZ G (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) → MatZ G (q9 (ieval q12 i))
                                                                    (q13 i) → MatZ G (q4 (ieval q8 (ieval q12 i))) (q13 i)) q19 q243 (fun i => instLawTrivialSpaceUnit (Small G (q4 (ieval q8 (ieval q12 i))))) (fun i x => instLawForallHom)
                                                                    (fun i [Small G (q4 (ieval q8 (ieval q12 i)))] [Small G (q9 (ieval q12 i))] [Small G (q13 i)] A B =>
                                                                    { entry := fun i_1 k => Integer.sum fun j => A.entry i_1 j * B.entry j k, legal := q232 A B }) q242 :) :); (@plot_fun q7 (fun i => Obj) (fun i x => [inst : Small G (q4
                                                                    (ieval q8 i))] → [inst_1 : Small G (q9 i)] → [inst_2 : Small G x] → MatZ G (q4 (ieval q8 i)) (q9 i) → MatZ G (q9 i) x → MatZ G (q4 (ieval q8 i)) x) q6 q246 (fun i =>
                                                                    instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i {K} [Small G (q4 (ieval q8 i))] [Small G (q9 i)] [Small G K] A B =>
                                                                    { entry := fun i_1 k => Integer.sum fun j => A.entry i_1 j * B.entry j k, legal := q232 A B }) q245 :) :); (@plot_fun q2 (fun i => Obj) (fun i x =>
                                                                    {K : Obj} → [inst : Small G (q4 i)] → [inst_1 : Small G x] → [inst_2 : Small G K] → MatZ G (q4 i) x → MatZ G x K → MatZ G (q4 i) K) q6 q249 (fun i =>
                                                                    instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i {J K} [Small G (q4 i)] [Small G J] [Small G K] A B =>
                                                                    { entry := fun i_1 k => Integer.sum fun j => A.entry i_1 j * B.entry j k, legal := q232 A B }) q248 :) :);
                                                                    (@plot_fun q1 (fun i => Obj) (fun i x => {J K : Obj} → [inst : Small G x] → [inst_1 : Small G J] → [inst_2 : Small G K] → MatZ G x J → MatZ G J K → MatZ G x K) q6
                                                                       (Space.hom q6 q249) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom)
                                                                       (fun i {I J K} [Small G I] [Small G J] [Small G K] A B => { entry := fun i k => Integer.sum fun j => A.entry i j * B.entry j k, legal := q232 A B }) q251 :))

open Classical in
/-- Matrix selecting entries of the input according to a legal function. -/
def pick (G : Scale) {I J : Obj.{0}} [G.Small I] [G.Small J]
    (p : I → J) (hp : Legal p) : G.MatZ I J :=
  ⟨fun i j => if p i = j then 1 else 0, by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a_1 => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto J J_2)) (Plot.app (hp J_2) (Plot.app
                                             (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) a_1) (legal_auto 1 J_2) (legal_auto 0 J_2)⟩

set_option maxRecDepth 100000 in
theorem legal_pick : Legal (@pick G) := by unfold pick; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q14 := trivialSpace Unit
                                                                  let q23 := internalSpace Dyn
                                                                  let q24 := Space.hom q23 q23
                                                                  let q58 := fun x => x ∈ intRing G
                                                                  have q59 := @instAllLegalSubtype _ _ _ (instAllLegalEl (fixed ℤ)) q58
                                                                  have q81 := @Subring.instSubringClass (Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
                                                                  have q82 := @SubsemiringClass.addSubmonoidWithOneClass _ _ _ _ (@SubringClass.toSubsemiringClass _ _ _ _ q81)
                                                                  have q83 := @AddSubmonoidWithOneClass.toOneMemClass _ _ _ _ q82
                                                                  have q84 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ (@SubringClass.toSubsemiringClass _ _ _ _ q81)
                                                                  have q85 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q84
                                                                  have q117 := fun {q95 : Obj} {q96 : Obj} (q97 : Obj.El q95 → Obj.El q96) (q98 : Legal q97) (q99 : Probe) => have q115 := (fun (q100 : Probe) (q101 : Obj.El
                                                                    (Arr q100.obj q99.obj)) (q102 : Obj.El q100.obj → Obj.El q95) (q103 : Plot q102) => have q113 := (fun (q104 : Probe) (q105 : Obj.El (Arr q104.obj q100.obj))
                                                                    (q106 : Obj.El q104.obj → Obj.El q96) (q107 : Plot q106) => have q108 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q96 q104 :); have q109 := (Plot.app
                                                                    (@legal_ieval_const q104.obj q100.obj q105 q104) (plot_id q104) :); have q110 := (Plot.app (q98 q104) (Plot.app (Plot.asLegal q103 q104) q109) :); have q111 := (Plot.app
                                                                    (Plot.app (legal_internal_eq q104) q108) q110 :); (@plot_ite _ _ _ _ _ (fun i => Classical.propDecidable (q97 (q102 (ieval q105 i)) = q106 i)) _ _ (Plot.app q111 q107)
                                                                    (@legal_auto _ _ _ q59 1 q104) (@legal_auto _ _ _ q59 0 q104) :) :); (@plot_fun q100 (fun i => Obj.El q96) (fun i x => Integer G) q23 q23 (fun i =>
                                                                    instLawElInternalSpaceDyn q96) (fun i x => instLawSubtype q58) (fun (i : Obj.El q100.obj) => fun (j : Obj.El q96) => @ite (Integer G) (q97 (q102 i) = j)
                                                                    (Classical.propDecidable (q97 (q102 i) = j)) 1 0) q113 :) :);
                                                                    (@plot_fun q99 (fun i => Obj.El q95) (fun i x => Obj.El q96 → Integer G) q23 q24 (fun i => instLawElInternalSpaceDyn q95) (fun i x => instLawForallHom) (fun
                                                                       (i : Obj.El q99.obj) => fun (x19 : Obj.El q95) => fun (j : Obj.El q96) => @ite (Integer G) (q97 x19 = j) (Classical.propDecidable (q97 x19 = j)) 1 0) q115 :)
                                                                  let q122 := Space.hom q24 (Space.hom q14 q23)
                                                                  let q125 := Space.hom q14 q122
                                                                  let q128 := Space.hom q14 q125
                                                                  exact fun (q1 : Probe) => have q130 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) => have q127 := (fun
                                                                    (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : Obj.El.{3} (Probe.obj q6) → Obj.{0}) (q9 : Plot q8) => have q124 := (fun (q10 : Probe) (q11 : Obj.El
                                                                    (Arr q10.obj q6.obj)) (q12 : ∀ (j : Obj.El q10.obj), Small G (q4 (ieval q7 (ieval q11 j)))) (q13 : Plot q12) => have q121 := (fun (q15 : Probe) (q16 : Obj.El
                                                                    (Arr q15.obj q10.obj)) (q17 : ∀ (j : Obj.El q15.obj), Small G (q8 (ieval q11 (ieval q16 j)))) (q18 : Plot q17) => have q119 := (fun (q19 : Probe) (q20 : Obj.El
                                                                    (Arr q19.obj q15.obj)) (q21 : (j : Obj.El q19.obj) → Obj.El (q4 (ieval q7 (ieval q11 (ieval q16 (ieval q20 j))))) → Obj.El (q8 (ieval q11 (ieval q16 (ieval q20 j)))))
                                                                    (q22 : Plot q21) => have q94 := (fun (q25 : Probe) (q26 : Obj.El (Arr q25.obj q19.obj)) (q27 : ∀ (j : Obj.El q25.obj), Legal (q21 (ieval q26 j))) (q28 : Plot q27) =>
                                                                    have q29 := (Plot.app (@legal_ieval_const q25.obj q19.obj q26 q25) (plot_id q25) :); have q30 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q25) q29 :);
                                                                    have q31 := (Plot.app (@legal_ieval_const q15.obj q10.obj q16 q25) q30 :); have q32 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q25) q31 :); have q33 := (Plot.app
                                                                    (@legal_ieval_const q6.obj q2.obj q7 q25) q32 :); have q34 := (Plot.app (@legal_mk G q25) (Plot.app (Plot.asLegal q5 q25) q33) :); have q35 := (Plot.app q34 (Plot.app
                                                                    (Plot.asLegal q9 q25) q32) :); have q37 := (fun (q36 : Obj.El q25.obj) => q12 (ieval q16 (ieval q20 (ieval q26 q36))) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ q35 q37
                                                                    (@plot_proof q25 _ q37) :); have q40 := (fun (q39 : Obj.El q25.obj) => q17 (ieval q20 (ieval q26 q39)) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ q38 q40
                                                                    (@plot_proof q25 _ q40) :); have q63 := (fun (q42 : Probe) (q43 : Obj.El (Arr q42.obj q25.obj)) (q44 : (j : Obj.El q42.obj) → Obj.El (q4 (ieval q7 (ieval q11 (ieval q16
                                                                    (ieval q20 (ieval q26 (ieval q43 j)))))))) (q45 : Plot q44) => have q61 := (fun (q46 : Probe) (q47 : Obj.El (Arr q46.obj q42.obj)) (q48 : (j : Obj.El q46.obj) → Obj.El (q8
                                                                    (ieval q11 (ieval q16 (ieval q20 (ieval q26 (ieval q43 (ieval q47 j)))))))) (q49 : Plot q48) => have q50 := (Plot.app (@legal_ieval_const q46.obj q42.obj q47 q46)
                                                                    (plot_id q46) :); have q51 := (Plot.app (@legal_ieval_const q42.obj q25.obj q43 q46) q50 :); have q52 := (Plot.app (@legal_ieval_const q25.obj q19.obj q26 q46) q51 :);
                                                                    have q53 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q46) q52 :); have q54 := (Plot.app (@legal_ieval_const q15.obj q10.obj q16 q46) q53 :); have q55 := (Plot.app
                                                                    (@legal_ieval_const q10.obj q6.obj q11 q46) q54 :); have q56 := (Plot.app (legal_internal_eq q46) (Plot.app (Plot.asLegal q9 q46) q55) :); have q57 := (Plot.app (Plot.app
                                                                    (Plot.asLegal q22 q46) q52) (Plot.app (Plot.asLegal q45 q46) q50) :); (@plot_ite _ _ _ _ _ (fun i => Classical.propDecidable (q21 (ieval q26 (ieval q43 (ieval q47 i))) (q44
                                                                    (ieval q47 i)) = q48 i)) _ _ (Plot.app (Plot.app q56 q57) q49) (@legal_auto _ _ _ q59 1 q46) (@legal_auto _ _ _ q59 0 q46) :) :); (@plot_fun q42 (fun i => Obj.El (q8
                                                                    (ieval q11 (ieval q16 (ieval q20 (ieval q26 (ieval q43 i))))))) (fun i x => Integer G) q23 q23 (fun i => instLawElInternalSpaceDyn (q8 (ieval q11 (ieval q16 (ieval q20
                                                                    (ieval q26 (ieval q43 i))))))) (fun i x => instLawSubtype q58) (fun (i : Obj.El q42.obj) => fun (j : Obj.El (q8 (ieval q11 (ieval q16 (ieval q20 (ieval q26
                                                                    (ieval q43 i))))))) => @ite (Integer G) (q21 (ieval q26 (ieval q43 i)) (q44 i) = j) (Classical.propDecidable (q21 (ieval q26 (ieval q43 i)) (q44 i) = j)) 1 0) q61 :) :);
                                                                    have q64 := (@plot_fun q25 (fun i => Obj.El (q4 (ieval q7 (ieval q11 (ieval q16 (ieval q20 (ieval q26 i))))))) (fun i x => Obj.El (q8 (ieval q11 (ieval q16 (ieval q20
                                                                    (ieval q26 i))))) → Integer G) q23 q24 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q16 (ieval q20 (ieval q26 i))))))) (fun i x => instLawForallHom)
                                                                    (fun (i : Obj.El q25.obj) => fun (x45 : Obj.El (q4 (ieval q7 (ieval q11 (ieval q16 (ieval q20 (ieval q26 i))))))) => fun (j : Obj.El (q8 (ieval q11 (ieval q16 (ieval q20
                                                                    (ieval q26 i)))))) => @ite (Integer G) (q21 (ieval q26 i) x45 = j) (Classical.propDecidable (q21 (ieval q26 i) x45 = j)) 1 0) q63 :);
                                                                    have q92 : (∀ (q65 : Obj.El q25.obj), ∀ (q66 : Probe), @Plot q66 (fun i => Obj.El (q4 (ieval q7 (ieval q11 (ieval q16 (ieval q20 (ieval q26 q65)))))) → Obj.El (q8
                                                                      (ieval q11 (ieval q16 (ieval q20 (ieval q26 q65))))) → Integer G) (Space.hom q23 q24) _ (fun (i : Obj.El q66.obj) => fun (x56 : Obj.El (q4 (ieval q7 (ieval q11 (ieval q16
                                                                      (ieval q20 (ieval q26 q65))))))) => fun (j : Obj.El (q8 (ieval q11 (ieval q16 (ieval q20 (ieval q26 q65)))))) => @ite (Integer G) (q21 (ieval q26 q65) x56 = j)
                                                                      (Classical.propDecidable (q21 (ieval q26 q65) x56 = j)) 1 0)) := (fun (q65 : Obj.El q25.obj) => let q70 := (q4 (ieval q7 (ieval q11 (ieval q16 (ieval q20
                                                                    (ieval q26 q65))))) :); let q75 := (q8 (ieval q11 (ieval q16 (ieval q20 (ieval q26 q65)))) :); (fun (q66 : Probe) => have q89 := (fun (q67 : Probe) (q68 : Obj.El
                                                                    (Arr q67.obj q66.obj)) (q69 : Obj.El q67.obj → Obj.El q70) (q71 : Plot q69) => have q87 := (fun (q72 : Probe) (q73 : Obj.El (Arr q72.obj q67.obj))
                                                                    (q74 : Obj.El q72.obj → Obj.El q75) (q76 : Plot q74) => have q77 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q75 q72 :); have q78 := (Plot.app
                                                                    (@legal_ieval_const q72.obj q67.obj q73 q72) (plot_id q72) :); have q79 := (Plot.app (q27 q65 q72) (Plot.app (Plot.asLegal q71 q72) q78) :); have q80 := (Plot.app (Plot.app
                                                                    (legal_internal_eq q72) q77) q79 :); (@plot_ite _ _ _ _ _ (fun i => Classical.propDecidable (q21 (ieval q26 q65) (q69 (ieval q73 i)) = q74 i)) _ _ (Plot.app q80 q76)
                                                                    (@legal_auto _ _ _ q59 1 q72) (@legal_auto _ _ _ q59 0 q72) :) :); (@plot_fun q67 (fun i => Obj.El q75) (fun i x => Integer G) q23 q23 (fun i =>
                                                                    instLawElInternalSpaceDyn q75) (fun i x => instLawSubtype q58) (fun (i : Obj.El q67.obj) => fun (j : Obj.El q75) => @ite (Integer G) (q21 (ieval q26 q65) (q69 i) = j)
                                                                    (Classical.propDecidable (q21 (ieval q26 q65) (q69 i) = j)) 1 0) q87 :) :); (@plot_fun q66 (fun i => Obj.El q70) (fun i x => Obj.El q75 → Integer G) q23 q24 (fun i =>
                                                                    instLawElInternalSpaceDyn q70) (fun i x => instLawForallHom) (fun (i : Obj.El q66.obj) => fun (x56 : Obj.El q70) => fun (j : Obj.El q75) => @ite (Integer G) (q21
                                                                    (ieval q26 q65) x56 = j) (Classical.propDecidable (q21 (ieval q26 q65) x56 = j)) 1 0) q89 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q41 q64) q92
                                                                    (@plot_proof q25 _ q92) :) :); (@plot_fun q19 (fun i => Legal (q21 i)) (fun i x => MatZ G (q4 (ieval q7 (ieval q11 (ieval q16 (ieval q20 i))))) (q8 (ieval q11 (ieval q16
                                                                    (ieval q20 i))))) q14 q23 (fun i => instLawTrivialSpaceUnit (Legal (q21 i))) (fun i x => instLawInternalSpaceDyn) (fun (i : Obj.El q19.obj) => fun (hp : Legal (q21 i)) =>
                                                                    @mk G (q4 (ieval q7 (ieval q11 (ieval q16 (ieval q20 i))))) (q8 (ieval q11 (ieval q16 (ieval q20 i)))) _ _ (fun (x37 : Obj.El (q4 (ieval q7 (ieval q11 (ieval q16
                                                                    (ieval q20 i)))))) => fun (j : Obj.El (q8 (ieval q11 (ieval q16 (ieval q20 i))))) => @ite (Integer G) (q21 i x37 = j) (Classical.propDecidable (q21 i x37 = j)) 1 0) (q117
                                                                    (q21 i) hp)) q94 :) :); (@plot_fun q15 (fun i => Obj.El (q4 (ieval q7 (ieval q11 (ieval q16 i)))) → Obj.El (q8 (ieval q11 (ieval q16 i)))) (fun i x => Legal x → MatZ G (q4
                                                                    (ieval q7 (ieval q11 (ieval q16 i)))) (q8 (ieval q11 (ieval q16 i)))) q24 (Space.hom q14 q23) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun
                                                                    (i : Obj.El q15.obj) => fun (p : Obj.El (q4 (ieval q7 (ieval q11 (ieval q16 i)))) → Obj.El (q8 (ieval q11 (ieval q16 i)))) => fun (hp : Legal p) => @mk G (q4 (ieval q7
                                                                    (ieval q11 (ieval q16 i)))) (q8 (ieval q11 (ieval q16 i))) _ _ (fun (x34 : Obj.El (q4 (ieval q7 (ieval q11 (ieval q16 i))))) => fun (j : Obj.El (q8 (ieval q11
                                                                    (ieval q16 i)))) => @ite (Integer G) (p x34 = j) (Classical.propDecidable (p x34 = j)) 1 0) (q117 p hp)) q119 :) :); (@plot_fun q10 (fun i => Small G (q8 (ieval q11 i)))
                                                                    (fun i x => (p : Obj.El (q4 (ieval q7 (ieval q11 i))) → Obj.El (q8 (ieval q11 i))) → Legal p → MatZ G (q4 (ieval q7 (ieval q11 i))) (q8 (ieval q11 i))) q14 q122 (fun i =>
                                                                    instLawTrivialSpaceUnit (Small G (q8 (ieval q11 i)))) (fun i x => instLawForallHom) (fun (i : Obj.El q10.obj) => fun [x29 : Small G (q8 (ieval q11 i))] => fun (p : Obj.El
                                                                    (q4 (ieval q7 (ieval q11 i))) → Obj.El (q8 (ieval q11 i))) => fun (hp : Legal p) => @mk G (q4 (ieval q7 (ieval q11 i))) (q8 (ieval q11 i)) _ _ (fun (x32 : Obj.El (q4
                                                                    (ieval q7 (ieval q11 i)))) => fun (j : Obj.El (q8 (ieval q11 i))) => @ite (Integer G) (p x32 = j) (Classical.propDecidable (p x32 = j)) 1 0) (q117 p hp)) q121 :) :);
                                                                    (@plot_fun q6 (fun i => Small G (q4 (ieval q7 i))) (fun i x => [inst : Small G (q8 i)] → (p : Obj.El (q4 (ieval q7 i)) → Obj.El (q8 i)) → Legal p → MatZ G (q4 (ieval q7 i))
                                                                    (q8 i)) q14 q125 (fun i => instLawTrivialSpaceUnit (Small G (q4 (ieval q7 i)))) (fun i x => instLawForallHom) (fun (i : Obj.El q6.obj) => fun [x26 : Small G (q4
                                                                    (ieval q7 i))] => fun [x27 : Small G (q8 i)] => fun (p : Obj.El (q4 (ieval q7 i)) → Obj.El (q8 i)) => fun (hp : Legal p) => @mk G (q4 (ieval q7 i)) (q8 i) _ _ (fun
                                                                    (x30 : Obj.El (q4 (ieval q7 i))) => fun (j : Obj.El (q8 i)) => @ite (Integer G) (p x30 = j) (Classical.propDecidable (p x30 = j)) 1 0) (q117 p hp)) q124 :) :);
                                                                    (@plot_fun q2 (fun i => Obj) (fun i x => [inst : Small G (q4 i)] → [inst_1 : Small G x] → (p : Obj.El (q4 i) → Obj.El x) → Legal p → MatZ G (q4 i) x)
                                                                    (internalSpace Dyn) q128 (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun (i : Obj.El q2.obj) => fun {J : Obj} =>
                                                                    fun [x24 : Small G (q4 i)] => fun [x25 : Small G J] => fun (p : Obj.El (q4 i) → Obj.El J) => fun (hp : Legal p) => @mk G (q4 i) J _ _ (fun (x28 : Obj.El (q4 i)) => fun
                                                                    (j : Obj.El J) => @ite (Integer G) (p x28 = j) (Classical.propDecidable (p x28 = j)) 1 0) (q117 p hp)) q127 :) :);
                                                                    (@plot_fun q1 (fun i => Obj) (fun i x => {J : Obj} → [inst : Small G x] → [inst_1 : Small G J] → (p : Obj.El x → Obj.El J) → Legal p → MatZ G x J) (internalSpace Dyn)
                                                                       (Space.hom (internalSpace Dyn) q128) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun (i : Obj.El q1.obj) =>
                                                                       fun {I : Obj} => fun {J : Obj} => fun [x21 : Small G I] => fun [x22 : Small G J] => fun (p : Obj.El I → Obj.El J) => fun (hp : Legal p) => @mk G I J _ _ (fun
                                                                       (x25 : Obj.El I) => fun (j : Obj.El J) => @ite (Integer G) (p x25 = j) (Classical.propDecidable (p x25 = j)) 1 0) (q117 p hp)) q130 :))

open Classical in
@[simp] theorem pick_entry (p : I → J) (hp : Legal p) (i j) :
    pick G p hp i j = if p i = j then 1 else 0 := rfl

@[simp] theorem pick_comp_entry (p : I → J) (hp : Legal p) (B : G.MatZ J K) (i k) :
    (pick G p hp).comp B i k = B (p i) k := by
  rw [comp_entry,Integer.sum_eq_single (p i) _ _ _]
  · rw [pick_entry,if_pos rfl,one_mul]
  · intro j h; rw [pick_entry,if_neg (Ne.symm h),zero_mul]
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     have q23 := @Subring.instSubringClass (Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
     have q24 := @SubringClass.toSubsemiringClass _ _ _ _ q23
     exact fun (q1 : Probe) => have q22 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El J) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) I q2 :);
       have q7 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) J q2 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (@legal_entry G q2) q6) q7) (fun (q8 : Obj.El q2.obj) => qi1) (plot_proof (fun
       (q8 : Obj.El q2.obj) => qi1)) :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : Obj.El q2.obj) => qi2) (plot_proof (fun (q10 : Obj.El q2.obj) => qi2)) :); have q12 := (@legal_auto _ _ _ (@instAllLegal _ _ _ qi1 qi2)
       (pick G p hp) q2 :); have q13 := (Plot.app (Plot.app q11 q12) (@legal_auto _ _ _ (instAllLegalEl I) i q2) :); have q14 := (Plot.app (@Integer.legal_mul G q2) (Plot.app q13 q5) :); have q15 := (@legal_auto _ _ _ (instAllLegalEl
       (GermKit.U.standard Type)) K q2 :); have q16 := (Plot.app (@Plot.app q2 _ _ _ _ _ _ _ (@legal_entry G q2) _ q7) q15 :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q16 (fun (q10 : Obj.El q2.obj) => qi2) (plot_proof (fun
       (q10 : Obj.El q2.obj) => qi2)) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ q17 (fun (q18 : Obj.El q2.obj) => qi3) (plot_proof (fun (q18 : Obj.El q2.obj) => qi3)) :); have q20 := (@legal_auto _ _ _
       (@instAllLegal _ _ _ qi2 qi3) B q2 :); have q21 := (Plot.app (Plot.app (Plot.app q19 q20) q5) (@legal_auto _ _ _ (instAllLegalEl K) k q2) :); (Plot.app q14 q21 :) :);
       (@plot_fun q1 (fun i => Obj.El J) (fun i x => Integer G) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawSubtype fun x => x ∈ intRing G) (fun i_1 j =>
          (pick G p hp).entry i j * B.entry j k) q22 :))

def transpose (A : G.MatZ I J) : G.MatZ J I :=
  ⟨fun j i => A i j, by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 _
                         let q6 := internalSpace Dyn
                         exact fun (q1 : Probe) => have q22 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El J) (q5 : Plot q4) => have q20 := (fun (q7 : Probe) (q8 : Obj.El (Arr q7.obj q2.obj))
                           (q9 : Obj.El q7.obj → Obj.El I) (q10 : Plot q9) => have q11 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) I q7 :); have q12 := (@legal_auto _ _ _ (instAllLegalEl
                           (GermKit.U.standard Type)) J q7 :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (@legal_entry G q7) q11) q12) (fun (q13 : Obj.El q7.obj) => qi1) (plot_proof (fun (q13 : Obj.El q7.obj) => qi1)) :);
                           have q16 := (@Plot.app _ _ _ _ _ _ _ _ q14 (fun (q15 : Obj.El q7.obj) => qi2) (plot_proof (fun (q15 : Obj.El q7.obj) => qi2)) :); have q17 := (@legal_auto _ _ _ (@instAllLegal _ _ _ qi1 qi2) A q7 :);
                           have q18 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); (Plot.app (Plot.app (Plot.app q16 q17) q10) (Plot.app (Plot.asLegal q5 q7) q18) :) :); (@plot_fun q2 (fun i => Obj.El I) (fun i x =>
                           Integer G) q6 q6 (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawSubtype fun x => x ∈ intRing G) (fun i i_1 => A.entry i_1 (q4 i)) q20 :) :);
                           (@plot_fun q1 (fun i => Obj.El J) (fun i x => Obj.El I → Integer G) q6 (Space.hom q6 q6) (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawForallHom) (fun i j i_1 => A.entry i_1 j) q22 :))⟩

set_option maxRecDepth 100000 in
theorem legal_transpose : Legal (@transpose G) := by unfold transpose; (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q22 := internalSpace Dyn
                                                                                 let q61 := fun x => x ∈ intRing G
                                                                                 let q64 := Space.hom q22 q22
                                                                                 have q130 := fun {q100 : Obj} {q101 : Obj} [q102 : Small G q100] [q103 : Small G q101] (q104 : MatZ G q100 q101) (q105 : Probe) => have q128 := (fun
                                                                                   (q106 : Probe) (q107 : Obj.El (Arr q106.obj q105.obj)) (q108 : Obj.El q106.obj → Obj.El q101) (q109 : Plot q108) => have q126 := (fun (q110 : Probe)
                                                                                   (q111 : Obj.El (Arr q110.obj q106.obj)) (q112 : Obj.El q110.obj → Obj.El q100) (q113 : Plot q112) => have q114 := (@legal_auto _ _ _ (instAllLegalEl
                                                                                   (GermKit.U.standard Type)) q100 q110 :); have q115 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q101 q110 :); have q116 := (Plot.app
                                                                                   (Plot.app (@legal_entry G q110) q114) q115 :); have q118 := (plot_proof (fun (q117 : Obj.El q110.obj) => q102) :);
                                                                                   have q119 := (@Plot.app _ _ _ _ _ _ _ _ q116 (fun (q117 : Obj.El q110.obj) => q102) q118 :); have q121 := (plot_proof (fun (q120 : Obj.El q110.obj) =>
                                                                                   q103) :); have q122 := (@Plot.app _ _ _ _ _ _ _ _ q119 (fun (q120 : Obj.El q110.obj) => q103) q121 :); have q123 := (@legal_auto _ _ _
                                                                                   (@instAllLegal _ _ _ q102 q103) q104 q110 :); have q124 := (Plot.app (@legal_ieval_const q110.obj q106.obj q111 q110) (plot_id q110) :); (Plot.app (Plot.app
                                                                                   (Plot.app q122 q123) q113) (Plot.app (Plot.asLegal q109 q110) q124) :) :); (@plot_fun q106 (fun i => Obj.El q100) (fun i x => Integer G) q22 q22 (fun i =>
                                                                                   instLawElInternalSpaceDyn q100) (fun i x => instLawSubtype q61) (fun i i_1 => q104.entry i_1 (q108 i)) q126 :) :);
                                                                                   (@plot_fun q105 (fun i => Obj.El q101) (fun i x => Obj.El q100 → Integer G) q22 q64 (fun i => instLawElInternalSpaceDyn q101) (fun i x => instLawForallHom)
                                                                                      (fun i j i_1 => q104.entry i_1 j) q128 :)
                                                                                 let q135 := Space.hom (trivialSpace Unit) q64
                                                                                 let q138 := Space.hom (trivialSpace Unit) q135
                                                                                 exact fun (q1 : Probe) => have q140 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) =>
                                                                                   have q137 := (fun (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : Obj.El.{3} (Probe.obj q6) → Obj.{0}) (q9 : Plot q8) => have q134 := (fun (q10 : Probe)
                                                                                   (q11 : Obj.El (Arr q10.obj q6.obj)) (q12 : ∀ (j : Obj.El q10.obj), Small G (q4 (ieval q7 (ieval q11 j)))) (q13 : Plot q12) => have q132 := (fun (q14 : Probe)
                                                                                   (q15 : Obj.El (Arr q14.obj q10.obj)) (q16 : ∀ (j : Obj.El q14.obj), Small G (q8 (ieval q11 (ieval q15 j)))) (q17 : Plot q16) => have q99 := (fun
                                                                                   (q18 : Probe) (q19 : Obj.El (Arr q18.obj q14.obj)) (q20 : (j : Obj.El q18.obj) → MatZ G (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 j))))) (q8 (ieval q11
                                                                                   (ieval q15 (ieval q19 j))))) (q21 : Plot q20) => have q23 := (Plot.app (@legal_ieval_const q18.obj q14.obj q19 q18) (plot_id q18) :); have q24 := (Plot.app
                                                                                   (@legal_ieval_const q14.obj q10.obj q15 q18) q23 :); have q25 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q18) q24 :); have q26 := (Plot.app
                                                                                   (@legal_mk G q18) (Plot.app (Plot.asLegal q9 q18) q25) :); have q27 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q18) q25 :); have q28 := (Plot.app q26
                                                                                   (Plot.app (Plot.asLegal q5 q18) q27) :); have q30 := (fun (q29 : Obj.El q18.obj) => q16 (ieval q19 q29) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q28 q30
                                                                                   (@plot_proof q18 _ q30) :); have q33 := (fun (q32 : Obj.El q18.obj) => q12 (ieval q15 (ieval q19 q32)) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q31 q33
                                                                                   (@plot_proof q18 _ q33) :); have q63 := (fun (q35 : Probe) (q36 : Obj.El (Arr q35.obj q18.obj)) (q37 : (j : Obj.El q35.obj) → Obj.El (q8 (ieval q11
                                                                                   (ieval q15 (ieval q19 (ieval q36 j)))))) (q38 : Plot q37) => have q60 := (fun (q39 : Probe) (q40 : Obj.El (Arr q39.obj q35.obj))
                                                                                   (q41 : (j : Obj.El q39.obj) → Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 (ieval q36 (ieval q40 j)))))))) (q42 : Plot q41) => have q43 := (Plot.app
                                                                                   (@legal_ieval_const q39.obj q35.obj q40 q39) (plot_id q39) :); have q44 := (Plot.app (@legal_ieval_const q35.obj q18.obj q36 q39) q43 :);
                                                                                   have q45 := (Plot.app (@legal_ieval_const q18.obj q14.obj q19 q39) q44 :); have q46 := (Plot.app (@legal_ieval_const q14.obj q10.obj q15 q39) q45 :);
                                                                                   have q47 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q39) q46 :); have q48 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q39) q47 :);
                                                                                   have q49 := (Plot.app (@legal_entry G q39) (Plot.app (Plot.asLegal q5 q39) q48) :); have q50 := (Plot.app q49 (Plot.app (Plot.asLegal q9 q39) q47) :);
                                                                                   have q53 := (fun (q51 : Obj.El q39.obj) => q12 (ieval q15 (ieval q19 (ieval q36 (ieval q40 q51)))) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q50 q53
                                                                                   (@plot_proof q39 _ q53) :); have q56 := (fun (q55 : Obj.El q39.obj) => q16 (ieval q19 (ieval q36 (ieval q40 q55))) :);
                                                                                   have q57 := (@Plot.app _ _ _ _ _ _ _ _ q54 q56 (@plot_proof q39 _ q56) :); have q58 := (Plot.app q57 (Plot.app (Plot.asLegal q21 q39) q44) :); (Plot.app
                                                                                   (Plot.app q58 q42) (Plot.app (Plot.asLegal q38 q39) q43) :) :); (@plot_fun q35 (fun i => Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19
                                                                                   (ieval q36 i))))))) (fun i x => Integer G) q22 q22 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 (ieval q36 i)))))))
                                                                                   (fun i x => instLawSubtype q61) (fun i i_1 => (q20 (ieval q36 i)).entry i_1 (q37 i)) q60 :) :); have q65 := (@plot_fun q18 (fun i => Obj.El (q8 (ieval q11
                                                                                   (ieval q15 (ieval q19 i))))) (fun i x => Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 i))))) → Integer G) q22 q64 (fun i =>
                                                                                   instLawElInternalSpaceDyn (q8 (ieval q11 (ieval q15 (ieval q19 i))))) (fun i x => instLawForallHom) (fun i j i_1 => (q20 i).entry i_1 j) q63 :);
                                                                                   have q97 : (∀ (q66 : Obj.El q18.obj) (q67 : Probe), Plot fun (i : Obj.El q67.obj) (j : Obj.El (q8 (ieval q11 (ieval q15 (ieval q19 q66))))) (i_1 : Obj.El (q4
                                                                                     (ieval q7 (ieval q11 (ieval q15 (ieval q19 q66)))))) => (q20 q66).entry i_1 j) := (fun (q66 : Obj.El q18.obj) => let q71 := (q8 (ieval q11 (ieval q15
                                                                                   (ieval q19 q66))) :); let q76 := (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q19 q66)))) :); have q86 := (@instAllLegal _ _ _ (q12 (ieval q15
                                                                                   (ieval q19 q66))) (q16 (ieval q19 q66)) :); have q91 := (q12 (ieval q15 (ieval q19 q66)) :); have q92 := (q16 (ieval q19 q66) :); (fun (q67 : Probe) =>
                                                                                   have q94 := (fun (q68 : Probe) (q69 : Obj.El (Arr q68.obj q67.obj)) (q70 : Obj.El q68.obj → Obj.El q71) (q72 : Plot q70) => have q90 := (fun (q73 : Probe)
                                                                                   (q74 : Obj.El (Arr q73.obj q68.obj)) (q75 : Obj.El q73.obj → Obj.El q76) (q77 : Plot q75) => have q78 := (@legal_auto _ _ _ (instAllLegalEl
                                                                                   (GermKit.U.standard Type)) q76 q73 :); have q79 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q71 q73 :); have q81 := (fun
                                                                                   (q80 : Obj.El q73.obj) => q12 (ieval q15 (ieval q19 q66)) :); have q82 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (@legal_entry G q73) q78) q79) q81
                                                                                   (@plot_proof q73 _ q81) :); have q84 := (fun (q83 : Obj.El q73.obj) => q16 (ieval q19 q66) :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ q82 q84
                                                                                   (@plot_proof q73 _ q84) :); have q87 := (Plot.app q85 (@legal_auto _ _ _ q86 (q20 q66) q73) :); have q88 := (Plot.app
                                                                                   (@legal_ieval_const q73.obj q68.obj q74 q73) (plot_id q73) :); (Plot.app (Plot.app q87 q77) (Plot.app (Plot.asLegal q72 q73) q88) :) :); (@plot_fun q68
                                                                                   (fun i => Obj.El q76) (fun i x => Integer G) q22 q22 (fun i => instLawElInternalSpaceDyn q76) (fun i x => instLawSubtype q61) (fun i i_1 =>
                                                                                   (q20 q66).entry i_1 (q70 i)) q90 :) :); (@plot_fun q67 (fun i => Obj.El q71) (fun i x => Obj.El q76 → Integer G) q22 q64 (fun i =>
                                                                                   instLawElInternalSpaceDyn q71) (fun i x => instLawForallHom) (fun i j i_1 => (q20 q66).entry i_1 j) q94 :) :) :); (@Plot.app _ _ _ _ _ _ _ _
                                                                                   (Plot.app q34 q65) q97 (@plot_proof q18 _ q97) :) :); (@plot_fun q14 (fun i => MatZ G (q4 (ieval q7 (ieval q11 (ieval q15 i)))) (q8 (ieval q11
                                                                                   (ieval q15 i)))) (fun i x => MatZ G (q8 (ieval q11 (ieval q15 i))) (q4 (ieval q7 (ieval q11 (ieval q15 i))))) q22 q22 (fun i => instLawInternalSpaceDyn)
                                                                                   (fun i x => instLawInternalSpaceDyn) (fun i A => { entry := fun j i_1 => A.entry i_1 j, legal := q130 A }) q99 :) :); (@plot_fun q10 (fun i => Small G (q8
                                                                                   (ieval q11 i))) (fun i x => MatZ G (q4 (ieval q7 (ieval q11 i))) (q8 (ieval q11 i)) → MatZ G (q8 (ieval q11 i)) (q4 (ieval q7 (ieval q11 i))))
                                                                                   (trivialSpace Unit) q64 (fun i => instLawTrivialSpaceUnit (Small G (q8 (ieval q11 i)))) (fun i x => instLawForallHom) (fun i [Small G (q8
                                                                                   (ieval q11 i))] A => { entry := fun j i_1 => A.entry i_1 j, legal := q130 A }) q132 :) :); (@plot_fun q6 (fun i => Small G (q4 (ieval q7 i))) (fun i x =>
                                                                                   [inst : Small G (q8 i)] → MatZ G (q4 (ieval q7 i)) (q8 i) → MatZ G (q8 i) (q4 (ieval q7 i))) (trivialSpace Unit) q135 (fun i => instLawTrivialSpaceUnit
                                                                                   (Small G (q4 (ieval q7 i)))) (fun i x => instLawForallHom) (fun i [Small G (q4 (ieval q7 i))] [Small G (q8 i)] A =>
                                                                                   { entry := fun j i_1 => A.entry i_1 j, legal := q130 A }) q134 :) :); (@plot_fun q2 (fun i => Obj) (fun i x => [inst : Small G
                                                                                   (q4 i)] → [inst_1 : Small G x] → MatZ G (q4 i) x → MatZ G x (q4 i)) (internalSpace Dyn) q138 (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type))
                                                                                   (fun i x => instLawForallHom) (fun i {J} [Small G (q4 i)] [Small G J] A => { entry := fun j i_1 => A.entry i_1 j, legal := q130 A }) q137 :) :);
                                                                                   (@plot_fun q1 (fun i => Obj) (fun i x => {J : Obj} → [inst : Small G x] → [inst_1 : Small G J] → MatZ G x J → MatZ G J x) (internalSpace Dyn) (Space.hom
                                                                                      (internalSpace Dyn) q138) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom)
                                                                                      (fun i {I J} [Small G I] [Small G J] A => { entry := fun j i => A.entry i j, legal := q130 A }) q140 :))
@[simp] theorem transpose_entry (A : G.MatZ I J) (j i) : A.transpose j i = A i j := rfl

@[simp] theorem comp_pick_transpose_entry (A : G.MatZ I J) (p : K → J) (hp : Legal p) (i k) :
    A.comp (pick G p hp).transpose i k = A i (p k) := by
  rw [comp_entry,Integer.sum_eq_single (p k) _ _ _]
  · rw [transpose_entry,pick_entry,if_pos rfl,mul_one]
  · intro j h; rw [transpose_entry,pick_entry,if_neg (Ne.symm h),mul_zero]
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     have q23 := @Subring.instSubringClass (Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
     have q24 := @SubringClass.toSubsemiringClass _ _ _ _ q23
     exact fun (q1 : Probe) => have q22 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El J) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) I q2 :);
       have q7 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) J q2 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (@legal_entry G q2) q6) q7) (fun (q8 : Obj.El q2.obj) => qi1) (plot_proof (fun
       (q8 : Obj.El q2.obj) => qi1)) :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : Obj.El q2.obj) => qi2) (plot_proof (fun (q10 : Obj.El q2.obj) => qi2)) :); have q12 := (@legal_auto _ _ _ (@instAllLegal _ _ _ qi1 qi2) A q2 :);
       have q13 := (Plot.app (Plot.app q11 q12) (@legal_auto _ _ _ (instAllLegalEl I) i q2) :); have q14 := (Plot.app (@Integer.legal_mul G q2) (Plot.app q13 q5) :); have q15 := (@legal_auto _ _ _ (instAllLegalEl
       (GermKit.U.standard Type)) K q2 :); have q16 := (Plot.app (@Plot.app q2 _ _ _ _ _ _ _ (@legal_entry G q2) _ q7) q15 :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q16 (fun (q10 : Obj.El q2.obj) => qi2) (plot_proof (fun
       (q10 : Obj.El q2.obj) => qi2)) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ q17 (fun (q18 : Obj.El q2.obj) => qi3) (plot_proof (fun (q18 : Obj.El q2.obj) => qi3)) :); have q20 := (@legal_auto _ _ _ (@instAllLegal _ _ _ qi2 qi3)
       (transpose (pick G p hp)) q2 :); have q21 := (Plot.app (Plot.app (Plot.app q19 q20) q5) (@legal_auto _ _ _ (instAllLegalEl K) k q2) :); (Plot.app q14 q21 :) :);
       (@plot_fun q1 (fun i => Obj.El J) (fun i x => Integer G) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawSubtype fun x => x ∈ intRing G) (fun i_1 j => A.entry i j * (transpose
          (pick G p hp)).entry j k) q22 :))

def id (G : Scale) (I : Obj.{0}) [G.Small I] : G.MatZ I I :=
  pick (hp := by exact fun I_1 => plot_fun fun J r x a => a) G (fun i => i)

theorem legal_id : Legal (@id G) := by unfold id; (set_option backward.isDefEq.respectTransparency false in
                                                            let q19 := internalSpace Dyn
                                                            exact fun (q1 : Probe) => have q37 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) => have q35 := (fun (q6 : Probe)
                                                              (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : ∀ (j : Obj.El q6.obj), Small G (q4 (ieval q7 j))) (q9 : Plot q8) => have q10 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6)
                                                              (plot_id q6) :); have q11 := (Plot.app (@legal_pick G q6) (Plot.app (Plot.asLegal q5 q6) q10) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q11 (Plot.app
                                                              (Plot.asLegal q5 q6) q10)) (fun (q12 : Obj.El q6.obj) => q8 q12) (plot_proof (fun (q12 : Obj.El q6.obj) => q8 q12)) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun
                                                              (q12 : Obj.El q6.obj) => q8 q12) (plot_proof (fun (q12 : Obj.El q6.obj) => q8 q12)) :); have q20 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q6.obj))
                                                              (q17 : (j : Obj.El q15.obj) → Obj.El (q4 (ieval q7 (ieval q16 j)))) (q18 : Plot q17) => q18 :); have q21 := (@plot_fun q6 (fun i => Obj.El (q4 (ieval q7 i))) (fun i x => Obj.El
                                                              (q4 (ieval q7 i))) q19 q19 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 i))) (fun i x => instLawElInternalSpaceDyn (q4 (ieval q7 i))) (fun i i_1 => i_1) q20 :);
                                                              have q32 : (∀ (q22 : Obj.El q6.obj) (q23 : Probe), Plot fun (i : Obj.El q23.obj) (i_1 : Obj.El (q4 (ieval q7 q22))) => i_1) := (fun (q22 : Obj.El q6.obj) => let q27 := (q4
                                                              (ieval q7 q22) :); (fun (q23 : Probe) => have q29 := (fun (q24 : Probe) (q25 : Obj.El (Arr q24.obj q23.obj)) (q26 : Obj.El q24.obj → Obj.El q27) (q28 : Plot q26) => q28 :);
                                                              (@plot_fun q23 (fun i => Obj.El q27) (fun i x => Obj.El q27) q19 q19 (fun i => instLawElInternalSpaceDyn q27) (fun i x => instLawElInternalSpaceDyn q27) (fun i i_1 =>
                                                              i_1) q29 :) :) :); have q33 := (@plot_proof _ (fun (i : Obj.El q6.obj) => (Legal fun (i : Obj.El (q4 (ieval q7 i))) => i)) q32 :); (@Plot.app _ _ _ _ _ _ _ _
                                                              (Plot.app q14 q21) q32 q33 :) :); (@plot_fun q2 (fun i => Small G (q4 i)) (fun i x => MatZ G (q4 i) (q4 i)) (trivialSpace Unit) q19 (fun i => instLawTrivialSpaceUnit (Small G
                                                              (q4 i))) (fun i x => instLawInternalSpaceDyn) (fun i [Small G (q4 i)] => pick G (fun i => i) (id._proof_1 (q4 i))) q35 :) :);
                                                              (@plot_fun q1 (fun i => Obj) (fun i x => [inst : Small G x] → MatZ G x x) (internalSpace Dyn) (Space.hom (trivialSpace Unit) q19) (fun i => instLawElInternalSpaceDyn
                                                                 (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i I [Small G I] => pick G (fun i => i) (id._proof_1 I)) q37 :))

open Classical in
@[simp] theorem id_entry (i j : I) : id G I i j = if i = j then 1 else 0 := rfl

end MatZ
end OAI.NumberTheory.RankCircuits.NSA.Scale
