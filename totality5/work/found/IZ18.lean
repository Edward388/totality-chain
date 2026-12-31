/-
  T165 (general), part G6a. found/IZ18 — the internal ultrapower as a
  structure with st (f is standard iff it is almost everywhere a constant
  of Y), inside a model of ZFC:
  * U-almost-everywhere equality Sim, and every formula (with ∈ and st) is
    invariant under it;
  * Łoś at constants: at the constant functions of v, an L0 formula holds
    iff it holds in Y at v;
  * satisfaction relative to Y, and in the ultrapower, are definable;
  * dependence on the free variables only (SatG).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ17

namespace Found

namespace IZ

open FO FOCT NBGc RF

variable (M : ZM)

theorem satG_agree {D : Type} (R : Nat → List D → Prop) (C : D → Prop) : (φ : Fm) → (k : Nat) → FV k φ →
    {v w : Nat → D} → (∀ n, n < k → v n = w n) → SatG R C φ v → SatG R C φ w
  | .atom r l, _, hf, _, _, h, s => by
    show R r (mapD _ l)
    rw [← mapD_agreeU h l hf]
    exact s
  | .bot, _, _, _, _, _, s => s
  | .conj a b, k, hf, _, _, h, s => ⟨satG_agree R C a k hf.1 h s.1, satG_agree R C b k hf.2 h s.2⟩
  | .disj a b, k, hf, _, _, h, s => s.elim (fun x => Or.inl (satG_agree R C a k hf.1 h x))
      (fun y => Or.inr (satG_agree R C b k hf.2 h y))
  | .imp a b, k, hf, _, _, h, s => fun x =>
      satG_agree R C b k hf.2 h (s (satG_agree R C a k hf.1 (fun n hn => (h n hn).symm) x))
  | .all a, k, hf, _, _, h, s => fun d hd => satG_agree R C a (k + 1) hf (ext_agreeU h d) (s d hd)
  | .ex a, k, hf, _, _, h, s => match s with
    | ⟨d, hd, x⟩ => ⟨d, hd, satG_agree R C a (k + 1) hf (ext_agreeU h d) x⟩

/-! ## definability of satisfaction relative to Y -/

def RM : Nat → List M.D → Prop := RI (fun x y => In M x y) (fun _ => False)

theorem satRM : (φ : Fm) → L0 φ → (C : M.D → Prop) → (v : Nat → M.D) → (SatG (RM M) C φ v ↔ SatG M.R C φ v)
  | .atom r l, hl, _, _ => by
    match r, l, hl with
    | 0, [_, _], _ => exact Iff.rfl
  | .bot, _, _, _ => Iff.rfl
  | .conj a b, hl, C, v => ⟨fun ⟨x, y⟩ => ⟨(satRM a hl.1 C v).1 x, (satRM b hl.2 C v).1 y⟩,
      fun ⟨x, y⟩ => ⟨(satRM a hl.1 C v).2 x, (satRM b hl.2 C v).2 y⟩⟩
  | .disj a b, hl, C, v => ⟨fun x => x.elim (fun x => .inl ((satRM a hl.1 C v).1 x)) (fun y => .inr ((satRM b hl.2 C v).1 y)),
      fun x => x.elim (fun x => .inl ((satRM a hl.1 C v).2 x)) (fun y => .inr ((satRM b hl.2 C v).2 y))⟩
  | .imp a b, hl, C, v => ⟨fun f x => (satRM b hl.2 C v).1 (f ((satRM a hl.1 C v).2 x)),
      fun f x => (satRM b hl.2 C v).2 (f ((satRM a hl.1 C v).1 x))⟩
  | .all a, hl, C, v => ⟨fun f d hd => (satRM a hl C (ext v d)).1 (f d hd), fun f d hd => (satRM a hl C (ext v d)).2 (f d hd)⟩
  | .ex a, hl, C, v => ⟨fun ⟨d, hd, x⟩ => ⟨d, hd, (satRM a hl C (ext v d)).1 x⟩,
      fun ⟨d, hd, x⟩ => ⟨d, hd, (satRM a hl C (ext v d)).2 x⟩⟩

/-- satisfaction relative to the set at position yi -/
theorem def_SatY (φ : Fm) (hl : L0 φ) (yi : Nat) (σ : Nat → Nat) :
    Def M (fun u => SatG M.R (YC M (u yi)) φ (fun n => u (σ n))) :=
  def_congr M (fun _ => satRM M φ hl _ _)
    (def_ren M (ρ3 yi yi yi σ) (def_interp M (fun _ x y => In M x y) (fun _ _ => False) (fun τ x => In M x (τ 0))
      (fun a b _ => def_mem M a b) (fun _ _ => def_false M) (fun a k => def_mem M a (0 + k)) φ (fun n => n + 3) 0))

/-! ## the ultrapower with st -/

def RSt (U Y : M.D) : Nat → List M.D → Prop := RI (EU M U) (STU M U Y)

/-- almost everywhere equal -/
def Sim (U f g : M.D) : Prop := AEU M U (fun i => ∀ a b, InG M f i a → InG M g i b → Ceq M.R a b)

theorem def_AEUx {P : (Nat → M.D) → Prop} (hP : Def M P) (ui : Nat) :
    Def M (fun u => ∃ A, In M A (u ui) ∧ ∀ i, In M i A → P (ext (ext u A) i)) :=
  def_ex M (def_and M (def_mem M 0 (ui + 1)) (def_all M (def_imp M (def_mem M 0 1) hP)))

theorem def_EU (ui fi gi : Nat) : Def M (fun u => EU M (u ui) (u fi) (u gi)) :=
  def_congr M (fun _ => Iff.rfl) (def_AEUx M (def_Ept M 0 (fi + 2) (gi + 2)) ui)

theorem def_STU (ui yi fi : Nat) : Def M (fun u => STU M (u ui) (u yi) (u fi)) :=
  def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 (yi + 1))
    (def_AEUx M (def_all M (def_imp M (def_InG M (fi + 4) 1 0) (def_ceq M 0 3))) (ui + 1))))

/-- satisfaction in the ultrapower is definable (τ 0 = U, τ 1 = I, τ 2 = Y) -/
theorem def_SatS (φ : Fm) (σ : Nat → Nat) (k : Nat) :
    Def M (fun u => SatG (RSt M (u (0 + k)) (u (2 + k))) (FnY M (u (1 + k)) (u (2 + k))) φ (fun n => u (σ n))) :=
  def_interp M (fun τ => EU M (τ 0)) (fun τ => STU M (τ 0) (τ 2)) (fun τ => FnY M (τ 1) (τ 2))
    (fun a b k => def_EU M (0 + k) a b) (fun a k => def_STU M (0 + k) (2 + k) a)
    (fun a k => def_FnY M (1 + k) (2 + k) a) φ σ k

section S

variable {I Y U F0 : M.D} (hU : PF M I F0 U) (hIU : In M I U)

include hU in
theorem sim_symm {f g : M.D} (h : Sim M U f g) : Sim M U g f :=
  aeu_mono M hU h (fun _ _ p a b ha hb => ceq_symm M.R (p b a hb ha))

include hIU in
theorem sim_refl {f : M.D} (hf : FnY M I Y f) : Sim M U f f :=
  ⟨I, hIU, fun i hi a b ha hb => hf.2 i a b hi ha hb⟩

include hU in
theorem eu_resp {f g f' g' : M.D} (hf : FnY M I Y f) (hg : FnY M I Y g) (e1 : Sim M U f f') (e2 : Sim M U g g')
    (h : EU M U f g) : EU M U f' g' :=
  aeu_mono M hU (aeu_and M hU h (aeu_and M hU e1 e2)) (fun i hi ⟨p, q1, q2⟩ a' b' ha' hb' =>
    match hf.1 i hi, hg.1 i hi with
    | ⟨a, _, ha⟩, ⟨b, _, hb⟩ => mem_ceq_r M (q2 b b' hb hb') (mem_ceq_l M (q1 a a' ha ha') (p a b ha hb)))

include hU in
theorem stu_resp {f f' : M.D} (hf : FnY M I Y f) (e : Sim M U f f') (h : STU M U Y f) : STU M U Y f' :=
  match h with
  | ⟨y, hy, hA⟩ => ⟨y, hy, aeu_mono M hU (aeu_and M hU hA e) (fun i hi ⟨p, q⟩ a' ha' =>
      match hf.1 i hi with
      | ⟨a, _, ha⟩ => ceq_trans M.R (ceq_symm M.R (q a a' ha ha')) (p a ha))⟩

include hU hIU in
/-- every formula is invariant under almost-everywhere equality -/
theorem satS_resp : (φ : Fm) → (fs gs : Nat → M.D) → (∀ n, FnY M I Y (fs n)) → (∀ n, FnY M I Y (gs n)) →
    (∀ n, Sim M U (fs n) (gs n)) → SatG (RSt M U Y) (FnY M I Y) φ fs → SatG (RSt M U Y) (FnY M I Y) φ gs
  | .atom r l, fs, gs, hf, hg, e, s => by
    match r, l with
    | 0, [] => exact s
    | 0, [_] => exact s
    | 0, [a, b] => exact eu_resp M hU (hf a) (hf b) (e a) (e b) s
    | 0, _ :: _ :: _ :: _ => exact s
    | 1, [] => exact s
    | 1, [a] => exact stu_resp M hU (hf a) (e a) s
    | 1, _ :: _ :: _ => exact s
    | _ + 2, _ => exact s
  | .bot, _, _, _, _, _, s => s
  | .conj a b, fs, gs, hf, hg, e, s => ⟨satS_resp a fs gs hf hg e s.1, satS_resp b fs gs hf hg e s.2⟩
  | .disj a b, fs, gs, hf, hg, e, s => s.elim (fun x => .inl (satS_resp a fs gs hf hg e x))
      (fun y => .inr (satS_resp b fs gs hf hg e y))
  | .imp a b, fs, gs, hf, hg, e, s => fun x =>
      satS_resp b fs gs hf hg e (s (satS_resp a gs fs hg hf (fun n => sim_symm M hU (e n)) x))
  | .all a, fs, gs, hf, hg, e, s => fun d hd => satS_resp a (ext fs d) (ext gs d)
      (fun n => match n with
        | 0 => hd
        | n + 1 => hf n) (fun n => match n with
        | 0 => hd
        | n + 1 => hg n) (fun n => match n with
        | 0 => ⟨I, hIU, fun i hi a b ha hb => hd.2 i a b hi ha hb⟩
        | n + 1 => e n) (s d hd)
  | .ex a, fs, gs, hf, hg, e, s => match s with
    | ⟨d, hd, x⟩ => ⟨d, hd, satS_resp a (ext fs d) (ext gs d)
      (fun n => match n with
        | 0 => hd
        | n + 1 => hf n) (fun n => match n with
        | 0 => hd
        | n + 1 => hg n) (fun n => match n with
        | 0 => ⟨I, hIU, fun i hi a b ha hb => hd.2 i a b hi ha hb⟩
        | n + 1 => e n) x⟩

def vecI3 (i I Y : M.D) : Nat → M.D
  | 0 => i
  | 1 => I
  | _ + 2 => Y

include hU hIU in
/-- Łoś at constants -/
theorem losC (K : CP.Classical') (hac : ACsem M)
    (hult : ∀ S C, SubS M S I → (∀ t, In M t C ↔ In M t I ∧ ¬ In M t S) → In M S U ∨ In M C U)
    (hY : ∃ y, In M y Y) (φ : Fm) (hl : L0 φ) (cs v : Nat → M.D) (hc : ∀ n, FnY M I Y (cs n))
    (hcv : ∀ n i, In M i I → InG M (cs n) i (v n)) :
    SatG (RSt M U Y) (FnY M I Y) φ cs ↔ SatG M.R (YC M Y) φ v :=
  (los M K hac hU hult hY φ hl cs hc).trans
    ⟨fun ⟨A, hA, hP⟩ => match hU.2.2.2.2 A hA with
      | ⟨i, hi⟩ => (pt_val M (τ := vecI3 M i I Y) (hU.1 A hA i hi) φ hl cs hc v
          (fun n => hcv n i (hU.1 A hA i hi))).1 (hP i hi),
     fun h => ⟨I, hIU, fun i hi => (pt_val M (τ := vecI3 M i I Y) hi φ hl cs hc v (fun n => hcv n i hi)).2 h⟩⟩

end S

end IZ

end Found

#print axioms Found.IZ.satG_agree
#print axioms Found.IZ.def_SatY
#print axioms Found.IZ.def_SatS
#print axioms Found.IZ.satS_resp
#print axioms Found.IZ.losC
#print axioms Found.IZ.satRM
#print axioms Found.IZ.def_AEUx
#print axioms Found.IZ.def_EU
#print axioms Found.IZ.def_STU
#print axioms Found.IZ.sim_symm
#print axioms Found.IZ.sim_refl
#print axioms Found.IZ.eu_resp
#print axioms Found.IZ.stu_resp
