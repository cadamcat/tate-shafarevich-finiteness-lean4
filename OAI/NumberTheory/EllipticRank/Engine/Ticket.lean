-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Point
public import OAI.NumberTheory.EllipticRank.Engine.Hit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor

/-- Card with wire output; will give zone. -/
abbrev Ticket (H : Motor b K) (A : K.Wire) := Card b (H.port A)

variable {E : H.Ticket A} {i : Socket s} {u : Op s} {x : H.Signal A} {p : H.Point o A}

/-- Points delivered by a ticket. -/
def pts (H : Motor b K) (E : H.Ticket A) (o : Obs G) : AddSubgroup (H.Point o A) :=
  subgroup
    (fun p => ∃ u : Op s, H.Plays o u ∧ H.Silent o (u ▷ E.g) ∧ H.snap o (u ⋆ₑ E.x) = p)
    ⟨0,.zero,.load_zero E.ok,by simp⟩
    (by
      rintro _ _ ⟨u,a,g,rfl⟩ ⟨v,d,h,rfl⟩
      exact ⟨_,a.sub d,g.load_sub h E.ok a.stable d.stable,by
        rw [Op.sub_act,(a.live E.good).snap_sub (d.live E.good)]⟩)

theorem plays_mem (E : H.Ticket A) (a : H.Plays o u) (g : H.Silent o (u ▷ E.g)) :
    H.snap o (u ⋆ₑ E.x) ∈ H.pts E o :=
  ⟨_,a,g,rfl⟩

theorem snap_mem (hx : H.Live o x) :
    H.snap o x ∈ H.pts E o ↔ H.Hit o (H.eye A) E x :=
  ⟨fun ⟨_,a,g,k⟩ => ⟨_,a,g,((a.live E.good).snap_eq hx).mp k⟩,
   fun ⟨_,a,g,k⟩ => ⟨_,a,g,((a.live E.good).snap_eq hx).mpr k⟩⟩

/-- Canonical fresh socket witness owner for a member with given representative. -/
def solver (H : Motor b K) {A : K.Wire} (E : H.Ticket A) (x : H.Signal A) :=
  E.mint x.home (H.eye A) x

set_option maxRecDepth 100000 in
theorem legal_solver : Legal (@solver _ _ _ _ H) := by unfold solver; (set_option backward.isDefEq.respectTransparency false in
                                                                                let q6 := internalSpace Dyn
                                                                                let q11 := H.toLayout
                                                                                have q23 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Alphabet)))
                                                                                let q36 := Space.hom q6 (Space.hom (internalSpace Dyn) q6)
                                                                                exact fun (q1 : Probe) => have q38 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → K.Wire) (q5 : Plot q4) => have q35 := (fun
                                                                                  (q7 : Probe) (q8 : Obj.El (Arr q7.obj q2.obj)) (q9 : (j : Obj.El q7.obj) → Ticket H (q4 (ieval q8 j))) (q10 : Plot q9) => have q33 := (fun (q12 : Probe)
                                                                                  (q13 : Obj.El (Arr q12.obj q7.obj)) (q14 : (j : Obj.El q12.obj) → Signal H (q4 (ieval q8 (ieval q13 j)))) (q15 : Plot q14) => have q16 := (Plot.app
                                                                                  (@legal_ieval_const q12.obj q7.obj q13 q12) (plot_id q12) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q12) q16 :); have q18 := (Plot.app
                                                                                  (@Layout.legal_port s G b K q11 q12) (Plot.app (Plot.asLegal q5 q12) q17) :); have q19 := (Plot.app (Plot.app (@Card.legal_mint s G b q12) q18) (Plot.app
                                                                                  (Plot.asLegal q10 q12) q16) :); have q22 := (fun (q20 : Obj.El q12.obj) => @Owner.collect._proof_1 s (Region.must (Expr.footprint (q14 q20))) :);
                                                                                  have q24 := (@legal_auto _ _ _ q23 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q12 :); have q27 := (fun
                                                                                  (q25 : Obj.El q12.obj) => @Expr.footprint._proof_1 s (q11.port (q4 (ieval q8 (ieval q13 q25)))) (q14 q25) :);
                                                                                  have q28 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 (@Transfer.Prog.plot_push q12 _ _ _ _ q14 (@Transfer.Prog.plot_push q12 _ _ _ _ _ q24 q18) q15) :);
                                                                                  have q29 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_must s q12) (fun i => Expr.footprint (q14 i)) q28 :); have q30 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                  Alphabet.Owner ρ.2 → Prop) q24 q29 :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun i => Expr.home (q14 i))
                                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q30) :); have q32 := (Plot.app (@Layout.legal_eye s G b K q11 q12) (Plot.app (Plot.asLegal q5 q12) q17) :);
                                                                                  (Plot.app (Plot.app q31 q32) q15 :) :); (@plot_fun q7 (fun i => Signal H (q4 (ieval q8 i))) (fun i x => Obj.El (fixed ℕ) → Owner s) q6
                                                                                  (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) q6) (fun i => instLawElInternalSpaceDyn (exprs (q11.port (q4 (ieval q8 i))))) (fun i x => instLawForallHom)
                                                                                  (fun i x => Card.mint (q9 i) (Expr.home x) (q11.eye (q4 (ieval q8 i))) x) q33 :) :); (@plot_fun q2 (fun i => Ticket H (q4 i)) (fun i x => Signal H
                                                                                  (q4 i) → Obj.El (fixed ℕ) → Owner s) Card.space q36 (fun i => Card.instLawSpace) (fun i x => instLawForallHom) (fun i E x => Card.mint E (Expr.home x)
                                                                                  (q11.eye (q4 i)) x) q35 :) :); (@plot_fun q1 (fun i => K.Wire) (fun i x => Ticket H x → Signal H x → Obj.El (fixed ℕ) → Owner s) q6 (Space.hom Card.space q36)
                                                                                                                    (fun i => K.wireLaw) (fun i x => instLawForallHom) (fun i {A} E x => Card.mint E (Expr.home x) (q11.eye A) x) q38 :))

@[simp] theorem solver_nonce (E : H.Ticket A) (x) (n) : (H.solver E x n).nonce = n := by
  simp [solver,Card.mint]

theorem solver_works (hx : H.Live o x) (m : H.snap o x ∈ H.pts E o) (n) :
    H.Ready o (H.solver E x n).socket ∧
    H.Silent o (plug (H.solver E x n).socket ▷ E.g) ∧
    H.snap o (plug (H.solver E x n).socket ⋆ₑ E.x) = H.snap o x := by
  obtain ⟨v,l⟩ := hx.home
  have z := (v.hit_iff (H.sense_eye _) hx.good l).mp ((snap_mem hx).mp m)
  obtain ⟨w,g⟩ := v.mint (H.sense_eye _) hx.good l z n
  exact ⟨w,g.fst,((w.plays.live E.good).snap_eq hx).mpr g.snd⟩

theorem owned (m : p ∈ H.pts E o) (n : ℕˢ) :
    ∃ j : Owner s, j.nonce = n ∧ H.Ready o j.socket ∧
      H.Silent o (plug j.socket ▷ E.g) ∧ H.snap o (plug j.socket ⋆ₑ E.x) = p := by
  obtain ⟨_,h,rfl⟩ := p.rep
  exact ⟨_,solver_nonce ..,solver_works h m n⟩

/-- Membership via socket solution. So we can work with these simpler substitutions! -/
theorem mem_pts :
    p ∈ H.pts E o ↔ ∃ i, H.Ready o i ∧ H.Silent o (plug i ▷ E.g) ∧
      H.snap o (plug i ⋆ₑ E.x) = p :=
  ⟨fun m => let ⟨_,_,h⟩ := owned m 0; ⟨_,h⟩,
   by rintro ⟨_,w,g,rfl⟩; exact plays_mem E w.plays g⟩

/-- Legal choice of socket solutions with specified nonces. -/
theorem legal_owned {I : NSA.Obj} [Testable I] {W : I → K.Wire}
    (T : ∀ i, H.Ticket (W i)) (p : ∀ i, H.Point o (W i))
    (m : ∀ i, p i ∈ H.pts (T i) o) (n : I → ℕˢ)
    (lw : Legal W) (lt : Legal T)
    (lp : Legal p) (ln : Legal n) :
    ∃ j : I → Owner s, Legal j ∧
      ∀ i, (j i).nonce = n i ∧ H.Ready o (j i).socket ∧
        H.Silent o (plug (j i).socket ▷ (T i).g) ∧
        H.snap o (plug (j i).socket ⋆ₑ (T i).x) = p i := by
  obtain ⟨x,_,h,rfl⟩ := rep_point lp
  exact ⟨fun i => H.solver (T i) (x i) (n i),by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_solver J) (Plot.app (lw J) ‹Plot x_1›)) (Plot.app (lt J) ‹Plot x_1›)) (Plot.app
                                                  (‹Legal x› J) ‹Plot x_1›)) (Plot.app (ln J) ‹Plot x_1›),
    fun i => ⟨solver_nonce ..,solver_works (h i) (m i) _⟩⟩
