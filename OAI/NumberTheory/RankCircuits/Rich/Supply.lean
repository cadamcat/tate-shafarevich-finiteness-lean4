-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Tuple
public import OAI.NumberTheory.RankCircuits.Rich.Optimization

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

def RSpace.prod (U V : RSpace) : RSpace where
  carrier := U.carrier × V.carrier
  live x := U.live (fun i => (x i).1) ∧ V.live (fun i => (x i).2)
  pull f h hf := ⟨U.pull f h.1 hf,V.pull f h.2 hf⟩
  split p _ l r := ⟨U.split p l.1 r.1,V.split p l.2 r.2⟩

instance {α : Type u} {β : Type v} {U V : RSpace} [RLaw α U] [RLaw β V] :
    RLaw (α × β) (U.prod V) :=
  ⟨fun x => (RLaw.mark x.1,RLaw.mark x.2)⟩

section
variable {I : Obj.{3}}
    {α : I → Type u} {β : I → Type v}
    {S : Space} [∀ i, Law (α i) S] {T : Space} [∀ i, Law (β i) T]
    {U : RSpace} [∀ i, RLaw (α i) U] {V : RSpace} [∀ i, RLaw (β i) V]

theorem Richly.pair {a : ∀ i, α i} {b : ∀ i, β i} (ha : Richly a) (hb : Richly b) :
    Richly (fun i => (a i, b i)) := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 qi2 qi3 qi4
                                         exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El I) (q5 : Plot q4) => plot_pair (Plot.app (legal ha q2) q5) (Plot.app
                                           (legal hb q2) q5) :); (@plot_fun q1 (fun i => Obj.El I) (fun i x => α x × β x) (internalSpace Dyn) (Space.prod S T) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdProd) (fun i i_1 =>
                                                                    (a i_1, b i_1)) q7 :)),ha.live,hb.live⟩

variable {x : ∀ i, α i × β i}

theorem Richly.fst (hx : Richly x) : Richly (fun i => (x i).1) :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 qi4
       exact fun (q1 : Probe) => have q6 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El I) (q5 : Plot q4) => plot_fst (Plot.app (legal hx q2) q5) :);
         (@plot_fun q1 (fun i => Obj.El I) (fun i => α) (internalSpace Dyn) S (fun i => instLawElInternalSpaceDyn I) (fun i => qi1) (fun i i_1 => (x i_1).1) q6 :)),hx.live.1⟩

theorem Richly.snd (hx : Richly x) : Richly (fun i => (x i).2) :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 qi4
       exact fun (q1 : Probe) => have q6 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El I) (q5 : Plot q4) => plot_snd (Plot.app (legal hx q2) q5) :);
         (@plot_fun q1 (fun i => Obj.El I) (fun i => β) (internalSpace Dyn) T (fun i => instLawElInternalSpaceDyn I) (fun i => qi2) (fun i i_1 => (x i_1).2) q6 :)),hx.live.2⟩

end

variable {I : Obj}
    {α : I → Type u} {β : I → Type v}
    {S : Space} [∀ i, Law (α i) S] {T : Space} [∀ i, Law (β i) T]
    {U : RSpace} [∀ i, RLaw (α i) U] {V : RSpace} [∀ i, RLaw (β i) V]

theorem TokenRack.legal_get (a : TokenRack α) : Legal a.get := by
  suffices h : ∀ (I_1 : Probe) (x : Obj.El ↑I_1 → Obj.El I), Plot x → ∀ (x_1 : Obj.El ↑I_1 → Obj.El a.T), Plot x_1 → Plot fun i => a.get (x i) (x_1 i) from fun I_1 => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun P r hr t ht => (?_ : Plot fun i => a.get (r i) (t i))
  exact plot_iff_legal.mpr (a.rich _ _ hr.internal ht.internal).legal

theorem Stocked.nonempty (s : Stocked α) (i : I) : Nonempty (α i) :=
  let ⟨a⟩ := s; a.ne.map (a.get i)

theorem Stocked.of_probe [Testable I] (h : ∀ (P : Probe) (r : P ⟶ᵢ I),
    Stocked (fun i => α (r i))) : Stocked α := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := I)
  exact Eq.mp (congrArg (fun g : I → I => Stocked (fun i => α (g i))) (funext e))
    ((h P r).pull (hf := by (set_option backward.isDefEq.respectTransparency false in
                  have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                    (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i))
                    (q11 : Rep q9.stage s q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                    have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : Obj.El (Arr I P.obj)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) =>
                    have q32 := (fun (q19 : Obj.El I) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                    (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _
                    (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.2 → ρ.2) (Arr I P.obj) _ s _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :);
                    have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj s q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24
                    (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj q15 q19) _ q29 :);
                    (Transfer.tr_eq _ _ (ieval s q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval s i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :);
                    have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g => ∀ (i : Obj.El I), ieval s i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :);
                    have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _
                    (Arr I P.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q43 :)
                  exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) s)

def SendsRich (f : ∀ i, α i → β i) :=
  ∀ (J : Obj.{3}) (r : J → I), IsInternal r → ∀ x : ∀ j, α (r j), Richly x →
    Richly (fun j => f (r j) (x j))

def TokenRack.image (a : TokenRack α) (f : ∀ i, α i → β i) (hf : SendsRich f)
    (s : ∀ i, Function.Surjective (f i)) : TokenRack β where
  T := a.T
  ne := a.ne
  get i t := f i (a.get i t)
  rich _ _ hr ht := hf _ _ hr _ (a.rich _ _ hr ht)
  surj i := (s i).comp (a.surj i)

theorem Stocked.image (a : Stocked α) (f : ∀ i, α i → β i) (hf : SendsRich f)
    (s : ∀ i, Function.Surjective (f i)) : Stocked β :=
  Nonempty.map (fun t => t.image f hf s) a

theorem Minted.image (a : Minted α) (f : ∀ i, α i → β i) (hf : SendsRich f)
    (s : ∀ i, Function.Surjective (f i))
    (l : ∀ (J : Obj.{3}) (r : J → I), IsInternal r → ∀ y : ∀ j, β (r j), Richly y →
      ∃ x : ∀ j, α (r j), Richly x ∧ y = fun j => f (r j) (x j)) :
    Minted β := by
  obtain ⟨t⟩ := a
  refine ⟨t.image f hf s, ?_⟩
  intro J r y hr hy
  obtain ⟨x,hx,rfl⟩ := l J r hr y hy
  obtain ⟨_,h,rfl⟩ := t.lift _ _ hr hx
  exact ⟨_,h,rfl⟩

theorem Minted.retract (a : Minted α) (f : ∀ i, α i → β i) (g : ∀ i, β i → α i)
    (hf : SendsRich f) (hg : SendsRich g) (e : ∀ i y, f i (g i y) = y) : Minted β :=
  a.image f hf (fun i y => ⟨_,e i y⟩)
    fun _ _ hr _ hy => ⟨_,hg _ _ hr _ hy,funext fun _ => (e _ _).symm⟩

def TokenRack.prod (a : TokenRack α) (b : TokenRack β) : TokenRack (fun i => α i × β i) where
  T := a.T ×ᵢ b.T
  ne := ⟨ipair a.ne.some b.ne.some⟩
  get i t := (a.get i (ifst t),b.get i (isnd t))
  rich := by intros; (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7 qi8 qi9
                      have q2 := fun (q1 : Obj.El qi5) => @ifst._proof_1 a.T b.T (qi7 q1)
                      have q3 := @RichMeta.boxed_read _ _ _ _ _ _ q2 (@RichMeta.internal_push qi5 _ _ _ _ qi7 (@isInternal_const qi5 _ _) (@IsInternal.boxed qi5 _ qi7 qi9))
                      have q4 := rich _ _ _ qi8 (@Boxed.internal _ _ (fun i => ifst (qi7 i)) q3)
                      have q6 := fun (q5 : Obj.El qi5) => @isnd._proof_1 a.T b.T (qi7 q5)
                      have q7 := @RichMeta.boxed_read _ _ _ _ _ _ q6 (@RichMeta.internal_push qi5 _ _ _ _ qi7 (@isInternal_const qi5 _ _) (@IsInternal.boxed qi5 _ qi7 qi9))
                      have q8 := rich _ _ _ qi8 (@Boxed.internal _ _ (fun i => isnd (qi7 i)) q7)
                      exact Richly.pair q4 q8)

  surj := by
    rintro i ⟨x,y⟩
    obtain ⟨t,rfl⟩ := a.surj i x
    obtain ⟨s,rfl⟩ := b.surj i y
    exact ⟨ipair t s, by simp⟩

theorem Stocked.prod (a : Stocked α) (b : Stocked β) : Stocked (fun i => α i × β i) :=
  let ⟨a⟩ := a; let ⟨b⟩ := b; ⟨a.prod b⟩

theorem Minted.prod (a : Minted α) (b : Minted β) : Minted (fun i => α i × β i) := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  refine ⟨a.prod b.toTokenRack, ?_⟩
  intro J r x hr hx
  obtain ⟨s,hs,es⟩ := a.lift _ _ hr hx.fst
  obtain ⟨t,ht,et⟩ := b.lift _ _ hr hx.snd
  refine ⟨fun j => ipair (s j) (t j),?_,?_⟩
  · change IsInternal (fun j => ipair (s j) (t j)); (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 qi2 qi3 qi4
                                                     have q2 := fun (q1 : Obj.El J) => @ipair._proof_1 a.T b.T (s q1) (t q1)
                                                     have q3 := @RichMeta.boxed_read _ _ _ _ _ _ q2 (@RichMeta.internal_push J _ _ _ _ t (@RichMeta.internal_push J _ _ _ _ s (@isInternal_const J _ _) (@IsInternal.boxed J _ s hs))
                                                       (@IsInternal.boxed J _ t ht))
                                                     exact @Boxed.internal _ _ (fun i => ipair (s i) (t i)) q3)
  · exact funext fun j => by simp [TokenRack.prod,←congrFun es j,←congrFun et j]

end OAI.NumberTheory.RankCircuits.NSA
