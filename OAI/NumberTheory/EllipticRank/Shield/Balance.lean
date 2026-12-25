-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.Fine
public import OAI.NumberTheory.EllipticRank.Shield.Suffix
public import OAI.NumberTheory.EllipticRank.Down.Fluency

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

/-- Shield law. A squeezed gated probe pays at most plain cost of
any probe on the other side of the squeeze. -/
def Balance : Prop :=
  ∀ (p : Profile t.span) (a b : Stencil) [z.G.Small a.I] [z.G.Small b.I],
    (∀ k, a.depth k ≤ p.target k) → (∀ k, p.target k ≤ b.depth k) →
    t.fee a ≤ t.cost b

lemma wear_of_balance {z : Plates plain} [Pages z] (hz : Thin z)
    (h : ∀ [HIdx z.L] (t : Deck z), t.Balance) : Wear z := by
  intro _ t g M piv lo hi V W sw
  obtain ⟨p,q⟩ := Profile.squeeze t.index lo hi sw.slope sw.bound
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨a,b,l,r,below,above,w⟩ := t.fine p hz e
  exact (t.sleeve_bound a b (fun k => (below k).trans (above k))
    (h t p a b below above) piv sw
    (fun i => (below _).trans (q i).2) (fun i => (q i).1.trans (above _))).trans
      (add_le_add le_rfl w)

/-- Gated scan matrices (canonical endos to be followed by restriction). -/
abbrev path (a : Stencil) (i : a.I) :=
  z.vertical t.p (z.front (zMask (t.tile a i))) *
    (z.vertical t.p (z.front t.B) * (t.clear * z.atPrime t.p t.back))

set_option maxRecDepth 100000 in
lemma legal_path (a) : Legal (t.path a) := by unfold path; (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1
                                                                     let q7 := z.toParams
                                                                     let q8 := q7.toSettings
                                                                     let q9 := q7.toAmbient
                                                                     let q10 := q9.k
                                                                     let q11 := NF.fin q10 t.p
                                                                     let q12 := NF.Gal q10
                                                                     let q13 := q8.L
                                                                     let q14 := Params.localMat q7 t.p
                                                                     have q15 := Settings.finite q8
                                                                     let q16 := Params.vertical q7 t.p (Params.front q7 t.B) * (clear t * Params.atPrime q7 t.p (back t))
                                                                     let q19 := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => StationField
                                                                     have q20 := instAllLegalEl (fixed (Option { ρ : Sigma q19 // Finite ρ.1.2 }))
                                                                     let q25 := fun (ρ : PUnit.{1}) => StationField
                                                                     have q26 := instAllLegalEl (fixed (Option ((_ : (_ : Sigma q25) × Nat.Primes) × Type)))
                                                                     let q27 := Transfer.Prog.push PUnit.{1} q25 (fixed StationField) Transfer.Prog.empty q10
                                                                     have q32 := instAllLegalEl (fixed (Option ((_ : Sigma q25) × Type)))
                                                                     have q37 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × StationField)))
                                                                     let q38 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q13
                                                                     have q43 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                     have q46 := instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2)))
                                                                     let q47 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q13
                                                                     have q54 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × (ℕ → ℕ)) × ℕ)))
                                                                     let q64 := fun (ρ : { ρ : Sigma q19 // Finite ρ.1.2 }) => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K
                                                                     exact fun (q1 : Probe) => have q67 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (Stencil.I a)) (q5 : Plot q4) =>
                                                                       have q18 := (fun (q6 : NSA.Obj.El q2.obj) => @NF.instMulElArrMatOfHFinite_1._proof_2 q10 q11 q12 _ (Settings.finite q8) (Params.vertical q7 t.p (Params.front q7 (zMask
                                                                       (tile t a (q4 q6))))) q16 :); have q21 := (@legal_auto _ _ _ q20 (Transfer.Prog.assumeProof (Sigma q19) (fun ρ => Finite ρ.1.2) (HFinite q13) (Transfer.Prog.push
                                                                       ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q19 (fixed StationField) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
                                                                       (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                       (GermKit.U.standard Type) Transfer.Prog.empty q11) q12) q13) q10) q15) q2 :); have q24 := (fun (q22 : NSA.Obj.El q2.obj) => Params.atPrime._proof_1 q7 t.p
                                                                       (Params.vert q7 (Params.front q7 (zMask (tile t a (q4 q22))))) :); have q28 := (@legal_auto _ _ _ q26 (Transfer.Prog.push ((_ : Sigma q25) × Nat.Primes) (fun ρ => Type)
                                                                       (GermKit.U.standard Type) (Transfer.Prog.push (Sigma q25) (fun ρ => Nat.Primes) hPrimes q27 t.p) q13) q2 :); have q31 := (fun (q29 : NSA.Obj.El q2.obj) =>
                                                                       Params.vert._proof_1 q7 (Params.front q7 (zMask (tile t a (q4 q29)))) :); have q33 := (@legal_auto _ _ _ q32 (Transfer.Prog.push (Sigma q25) (fun ρ => Type)
                                                                       (GermKit.U.standard Type) q27 q13) q2 :); have q36 := (fun (q34 : NSA.Obj.El q2.obj) => Params.fromInt._proof_1 q7 (Params.squareInt q7 (zMask (tile t a (q4 q34)))) :);
                                                                       have q39 := (@legal_auto _ _ _ q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) q38 q10) q2 :); have q42 := (fun
                                                                       (q40 : NSA.Obj.El q2.obj) => Params.squareInt._proof_1 q7 (zMask (tile t a (q4 q40))) :); have q45 := (fun (q44 : NSA.Obj.El q2.obj) => @zMask._proof_1 q13 qi1 (tile t a
                                                                       (q4 q44)) :); have q48 := (@legal_auto _ _ _ q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj q13) q47 idxDec) q2 :);
                                                                       have q51 := (fun (q49 : NSA.Obj.El q2.obj) => @select._proof_1 q13 t.index (Stencil.switch a (q4 q49)) :); have q53 := (fun (q52 : NSA.Obj.El q2.obj) =>
                                                                       Stencil.switch._proof_1 a (q4 q52) :); have q55 := (@legal_auto _ _ _ q54 (Transfer.Prog.push ((_ : PUnit.{1}) × (ℕ → ℕ)) (fun ρ => ℕ) (fixed ℕ)
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ → ℕ) (Line (fixed ℕ)) Transfer.Prog.empty a.bucket) a.n) q2 :); have q56 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                       Fin ρ.2) q55 q5 :); have q57 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ → Bool) _ _ (fun i => Stencil.switch a (q4 i)) (@legal_auto _ _ _ q43 q47 q2)
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q56) :); have q58 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 → ℕ) q57 (@legal_auto _ _ _ (@instAllLegalEl _) t.index q2) :);
                                                                       have q59 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Bool) _ _ (fun i => tile t a (q4 i)) q48 (@Transfer.Prog.plot_read _ _ _ _ _ _ q51 q58) :);
                                                                       have q60 := (@Transfer.Prog.plot_push _ _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) _ _ (fun i => zMask (tile t a (q4 i))) (@legal_auto _ _ _ q43 q38 q2)
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q59) :); have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) _ _ (fun i => Params.squareInt q7 (zMask
                                                                       (tile t a (q4 i)))) q39 (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q60) :); have q62 := (@Transfer.Prog.plot_push _ _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) _ _ (fun i =>
                                                                       Params.front q7 (zMask (tile t a (q4 i)))) q33 (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q61) :); have q63 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                       Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) _ _ (fun i => Params.vert q7 (Params.front q7 (zMask (tile t a (q4 i))))) q28
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q62) :); have q65 := (@Transfer.Prog.plot_push _ _ q64 _ _ (fun i => Params.vertical q7 t.p (Params.front q7 (zMask (tile t a
                                                                       (q4 i))))) q21 (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q63) :); have q66 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                       ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q65 (@legal_auto _ _ _ (instAllLegalEl q14) q16 q2) :);
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q66 :) :); (@plot_fun q1 (fun i => NSA.Obj.El (Stencil.I a)) (fun i x => NSA.Obj.El q14) (internalSpace Dyn)
                                                                                                                               (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (Stencil.I a)) (fun i x => instLawElInternalSpaceDyn q14)
                                                                                                                               (fun i i_1 => Params.vertical q7 t.p (Params.front q7 (zMask (tile t a i_1))) * q16) q67 :))

variable [Pages z]

lemma path_flies (a) (i) : z.Flies t.s t.p .canon .canon (t.path a i) :=
  z.flies_mul (t.flies ..)
    (z.flies_mul (t.flies ..) (z.flies_mul (t.flies_R le_rfl)
      (z.flies_from_sub (t.flies_spin ..) (t.flies_change _))))

lemma fee_fluency (a) [z.G.Small a.I] :
    t.fee a = z.fluency t.s t.p (t.out a) (t.path a) := by
  rw [fee,t.scan_rank]
  have e : t.row a (t.gated t.s) =
      fun i => z.rayCanon t.s t.p (t.out a i) (t.path a i) := by
    funext i
    unfold row gated tilt hw Plates.brY change
    have h := z.flies_from_sub (t.flies_spin t.s t.negative) (t.flies_change _)
    have k := z.flies_mul (t.flies_R le_rfl) h
    rw [z.fly_changeY t.live t.has z.valid_canon z.valid_sep z.valid_sep
        (t.flies_spin ..) (t.flies_change _),
      ← z.fly_mul t.live t.has z.valid_canon z.valid_sep z.valid_canon (t.flies_R le_rfl) h,
      ← z.fly_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon (t.flies ..) k,
      ← z.fly_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon (t.flies ..)
        (z.flies_mul (t.flies ..) k)]
    rfl
  rw [e]
  rfl
