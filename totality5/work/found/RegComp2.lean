/-
  T207/T145 line μ-recursive → register machines, part 2. found/RegComp2 —
  compilation of μ-recursive functions (found/ChurchTuring3) into
  structured register machines (found/RegComp1): inputs in given
  registers, output in a given register, scratch registers above a base;
  composition computes the inner functions into fresh registers, primitive
  recursion runs a counting loop (accumulator, counter, remaining count),
  minimisation searches upward until the value is zero.  Correctness: every
  terminating μ-recursive evaluation is carried out by the compiled
  program, leaving all registers below the base (except the output)
  unchanged.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.RegComp1
import found.EffectiveK1

namespace Found

namespace RC

open CT3 Rec K1

def rd (s : Store) : List Nat → List Nat
  | [] => []
  | x :: l => s x :: rd s l

def Low (l : List Nat) (b : Nat) : Prop := ∀ x, x ∈ l → x < b

def nthR : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, k + 1 => nthR l k

def outsFrom : Nat → Nat → List Nat
  | _, 0 => []
  | k, m + 1 => k :: outsFrom (k + 1) m

def cp (ins : List Nat) (i o t : Nat) : Prog := match nthR ins i with
  | some x => copy x o t
  | none => clear o

def precBody (pg : Prog) (fr : Nat) : Prog :=
  .seq pg (.seq (copy (fr + 3) fr (fr + 4)) (.seq (.inc (fr + 1)) (.dec (fr + 2))))

def precProg (pf pg : Prog) (x o fr : Nat) : Prog :=
  .seq pf (.seq (clear (fr + 1)) (.seq (copy x (fr + 2) (fr + 3)) (.seq (.loop (fr + 2) (precBody pg fr)) (copy fr o (fr + 4)))))

def muProg (pf : Prog) (o fr : Nat) : Prog :=
  .seq (clear fr) (.seq pf (.seq (.loop (fr + 1) (.seq (.inc fr) pf)) (copy fr o (fr + 2))))

mutual
def comp : MR → List Nat → Nat → Nat → Prog
  | .zero, _, o, _ => clear o
  | .succ, ins, o, fr => .seq (cp ins 0 o fr) (.inc o)
  | .proj i, ins, o, fr => cp ins i o fr
  | .comp f gs, ins, o, fr => .seq (compL gs ins fr (fr + gs.length)) (comp f (outsFrom fr gs.length) o (fr + gs.length))
  | .prec f _, [], o, fr => comp f [] o fr
  | .prec f g, x :: rest, o, fr =>
      precProg (comp f rest fr (fr + 4)) (comp g ((fr + 1) :: fr :: rest) (fr + 3) (fr + 4)) x o fr
  | .mu f, ins, o, fr => muProg (comp f (fr :: ins) (fr + 1) (fr + 2)) o fr
def compL : List MR → List Nat → Nat → Nat → Prog
  | [], _, _, b => clear b
  | g :: gs, ins, k, b => .seq (comp g ins k b) (compL gs ins (k + 1) b)
end

/-! ## helpers -/

theorem rd_frame (l : List Nat) (b : Nat) (hl : Low l b) (s t : Store) (h : ∀ q, q < b → t q = s q) :
    rd t l = rd s l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show t x :: rd t l = s x :: rd s l
    rw [h x (hl x (.head _)), ih (fun y m => hl y (.tail _ m))]

theorem low_mono {l : List Nat} {a b : Nat} (h : Low l a) (hab : a ≤ b) : Low l b :=
  fun x m => Nat.lt_of_lt_of_le (h x m) hab

theorem low_cons {x : Nat} {l : List Nat} {b : Nat} (hx : x < b) (h : Low l b) : Low (x :: l) b := fun y m => by
  cases m with
  | head => exact hx
  | tail _ m' => exact h y m'

theorem not_mem_low {l : List Nat} {b : Nat} (h : Low l b) (o : Nat) (ho : b ≤ o) : o ∉ l :=
  fun m => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h o m) ho)

theorem nthR_spec (s : Store) : (l : List Nat) → (i : Nat) →
    (∀ x, nthR l i = some x → x ∈ l ∧ nth (rd s l) i = s x) ∧ (nthR l i = none → nth (rd s l) i = 0)
  | [], _ => ⟨(fun _ h => nomatch h), fun _ => rfl⟩
  | y :: l, 0 => ⟨fun x h => by
      have e : y = x := Option.some.inj h
      subst e
      exact ⟨.head _, rfl⟩, (fun h => nomatch h)⟩
  | y :: l, k + 1 => ⟨fun x h => match (nthR_spec s l k).1 x h with
      | ⟨m, e⟩ => ⟨.tail _ m, e⟩, fun h => (nthR_spec s l k).2 h⟩

theorem cp_spec (ins : List Nat) (i o t : Nat) (s : Store) (hl : Low ins t) (ho : o < t) (hn : o ∉ ins) :
    ∃ s', Run (cp ins i o t) s s' ∧ s' o = nth (rd s ins) i ∧ ∀ q, q < t → q ≠ o → s' q = s q := by
  unfold cp
  match h : nthR ins i with
  | some x =>
    have hx := (nthR_spec s ins i).1 x h
    have hxo : x ≠ o := fun e => hn (e ▸ hx.1)
    have hxt : x ≠ t := fun e => Nat.lt_irrefl _ (e ▸ hl x hx.1)
    have hot : o ≠ t := fun e => Nat.lt_irrefl _ (e ▸ ho)
    match copy_spec x o t hxo hxt hot s with
    | ⟨s', r, h1, _, _, hf⟩ => exact ⟨s', r, h1.trans hx.2.symm, fun q hq qo => hf q qo (fun e => Nat.lt_irrefl _ (e ▸ hq))⟩
  | none =>
    match clear_ex o s with
    | ⟨s', r, h1, hf⟩ => exact ⟨s', r, h1.trans ((nthR_spec s ins i).2 h).symm, fun q _ qo => hf q qo⟩

theorem lt_ne {q fr : Nat} (h : q < fr) (i : Nat) : q ≠ fr + i := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (e ▸ Nat.le_add_right fr i))

theorem add_cancel' : (k : Nat) → {i j : Nat} → k + i = k + j → i = j
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, _, _, h => add_cancel' k (Nat.succ.inj (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))

theorem ne_off (fr : Nat) {i j : Nat} (h : i ≠ j) : fr + i ≠ fr + j := fun e => h (add_cancel' fr e)

theorem low_outs : (k m : Nat) → Low (outsFrom k m) (k + m)
  | _, 0 => fun _ m => nomatch m
  | k, m + 1 => low_cons (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (by rw [Nat.add_succ]; exact Nat.succ_le_succ (Nat.le_add_right k m)))
      (fun x hx => by
        have := low_outs (k + 1) m x hx
        rw [Nat.succ_add] at this
        exact this)

theorem outs_ge : (k m : Nat) → ∀ x, x ∈ outsFrom k m → k ≤ x
  | _, 0 => fun _ h => nomatch h
  | k, m + 1 => fun x h => by
    cases h with
    | head => exact Nat.le_refl _
    | tail _ h' => exact Nat.le_of_succ_le (outs_ge (k + 1) m x h')

theorem prec_down {f g : MR} {rest : List Nat} : (d j v : Nat) → Ev (.prec f g) ((j + d) :: rest) v →
    ∃ w, Ev (.prec f g) (j :: rest) w
  | 0, _, v, h => ⟨v, h⟩
  | d + 1, j, _, h => match inv_prec h rfl with
    | Or.inl ⟨e, _⟩ => nomatch e
    | Or.inr (Or.inl ⟨_, e, _⟩) => Nat.noConfusion (List.cons.inj e).1
    | Or.inr (Or.inr ⟨k, rest', v0, e, p, _⟩) => by
      have e1 := Nat.succ.inj (List.cons.inj e).1
      have e2 := (List.cons.inj e).2
      subst e2
      rw [← e1] at p
      exact prec_down d j v0 p

theorem prec_step {f g : MR} {rest : List Nat} {c w : Nat} (h : Ev (.prec f g) ((c + 1) :: rest) w) :
    ∃ w', Ev (.prec f g) (c :: rest) w' ∧ Ev g (c :: w' :: rest) w :=
  match inv_prec h rfl with
  | Or.inl ⟨e, _⟩ => nomatch e
  | Or.inr (Or.inl ⟨_, e, _⟩) => Nat.noConfusion (List.cons.inj e).1
  | Or.inr (Or.inr ⟨k, rest', v0, e, p, q⟩) => by
    have e1 := Nat.succ.inj (List.cons.inj e).1
    have e2 := (List.cons.inj e).2
    subst e1 e2
    exact ⟨v0, p, q⟩

theorem prec_base {f g : MR} {rest : List Nat} {w : Nat} (h : Ev (.prec f g) (0 :: rest) w) : Ev f rest w :=
  match inv_prec h rfl with
  | Or.inl ⟨e, _⟩ => nomatch e
  | Or.inr (Or.inl ⟨_, e, p⟩) => by
    have e2 := (List.cons.inj e).2
    subst e2
    exact p
  | Or.inr (Or.inr ⟨_, _, _, e, _, _⟩) => Nat.noConfusion (List.cons.inj e).1

theorem mu_head {f : MR} {args : List Nat} {j n : Nat} : MuS f args j n → ∃ v, Ev f (j :: args) v
  | .stop e => ⟨0, e⟩
  | .next e _ => ⟨_, e⟩

/-- the specification of a compiled program -/
def Spec (h : MR) : Prop := ∀ (ins : List Nat) (o fr : Nat) (s : Store) (n : Nat), Ev h (rd s ins) n →
  Low ins fr → o < fr → o ∉ ins → ∃ s', Run (comp h ins o fr) s s' ∧ s' o = n ∧ ∀ q, q < fr → q ≠ o → s' q = s q

theorem mem_cons' {a b : Nat} {l : List Nat} (h : a ∈ b :: l) : a = b ∨ a ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => exact Or.inr h

theorem nelit (i j : Nat) (h : bq i j = false) : i ≠ j := fun e => by
  rw [e, bq_self] at h
  exact Bool.noConfusion h

theorem ltlit (i j : Nat) (h : Nat.ble (i + 1) j = true) : i < j := Nat.le_of_ble_eq_true h

theorem offlt (fr : Nat) {i j : Nat} (h : i < j) : fr + i < fr + j := Nat.add_lt_add_left h fr

/-- the primitive recursion loop -/
theorem prec_loop (f g : MR) (IHg : Spec g) (rest : List Nat) (fr : Nat) (hr : Low rest fr) (s : Store) (n K : Nat)
    (d : Ev (.prec f g) (K :: rd s rest) n) : (m : Nat) → (t : Store) → t (fr + 2) = m → t (fr + 1) + m = K →
    Ev (.prec f g) (t (fr + 1) :: rd s rest) (t fr) → (∀ q, q < fr → t q = s q) →
    ∃ t', Run (.loop (fr + 2) (precBody (comp g ((fr + 1) :: fr :: rest) (fr + 3) (fr + 4)) fr)) t t' ∧
      t' fr = n ∧ ∀ q, q < fr → t' q = s q
  | 0, t, hD, hCK, hev, hfr => by
    have e : t (fr + 1) = K := hCK
    rw [e] at hev
    exact ⟨t, .loopZ hD, ev_det hev d, hfr⟩
  | m + 1, t, hD, hCK, hev, hfr => by
    have hK : (t (fr + 1) + 1) + m = K := by rw [Nat.add_assoc, Nat.add_comm 1 m]; exact hCK
    have d' : Ev (.prec f g) ((t (fr + 1) + 1 + m) :: rd s rest) n := by rw [hK]; exact d
    match prec_down m (t (fr + 1) + 1) n d' with
    | ⟨w', hw'⟩ => match prec_step hw' with
      | ⟨w'', p, q⟩ =>
        have ew : w'' = t fr := ev_det p hev
        have hrd : rd t rest = rd s rest := rd_frame rest fr hr s t hfr
        have q' : Ev g (rd t ((fr + 1) :: fr :: rest)) w' := by
          show Ev g (t (fr + 1) :: t fr :: rd t rest) w'
          rw [hrd, ← ew]; exact q
        have hl : Low ((fr + 1) :: fr :: rest) (fr + 4) :=
          low_cons (offlt fr (ltlit 1 4 rfl)) (low_cons (offlt fr (ltlit 0 4 rfl))
            (low_mono hr (Nat.le_add_right fr 4)))
        have hTn : fr + 3 ∉ ((fr + 1) :: fr :: rest) := fun mm =>
          (mem_cons' mm).elim (fun e => ne_off fr (nelit 3 1 rfl) e)
            (fun mm => (mem_cons' mm).elim (fun e => ne_off fr (nelit 3 0 rfl) e)
              (fun mm => not_mem_low hr (fr + 3) (Nat.le_add_right fr 3) mm))
        match IHg ((fr + 1) :: fr :: rest) (fr + 3) (fr + 4) t w' q' hl (offlt fr (ltlit 3 4 rfl)) hTn with
        | ⟨t1, r1, h1T, f1⟩ =>
          match copy_spec (fr + 3) fr (fr + 4) (ne_off fr (nelit 3 0 rfl)) (ne_off fr (nelit 3 4 rfl))
              (ne_off fr (nelit 0 4 rfl)) t1 with
          | ⟨t2, r2, h2A, _, _, f2⟩ =>
            let t3 := upd t2 (fr + 1) (t2 (fr + 1) + 1)
            let t4 := upd t3 (fr + 2) (t3 (fr + 2) - 1)
            have rb : Run (precBody (comp g ((fr + 1) :: fr :: rest) (fr + 3) (fr + 4)) fr) t t4 :=
              .seq r1 (.seq r2 (.seq .inc .dec))
            have c2 : t2 (fr + 1) = t (fr + 1) := (f2 _ (ne_off fr (nelit 1 0 rfl)) (ne_off fr (nelit 1 4 rfl))).trans
              (f1 _ (offlt fr (ltlit 1 4 rfl)) (ne_off fr (nelit 1 3 rfl)))
            have d2 : t2 (fr + 2) = t (fr + 2) := (f2 _ (ne_off fr (nelit 2 0 rfl)) (ne_off fr (nelit 2 4 rfl))).trans
              (f1 _ (offlt fr (ltlit 2 4 rfl)) (ne_off fr (nelit 2 3 rfl)))
            have c4 : t4 (fr + 1) = t (fr + 1) + 1 := by
              show upd t3 (fr + 2) _ (fr + 1) = _
              rw [upd_ne _ _ _ _ (ne_off fr (nelit 1 2 rfl))]
              show upd t2 (fr + 1) (t2 (fr + 1) + 1) (fr + 1) = _
              rw [upd_eq, c2]
            have dd4 : t4 (fr + 2) = m := by
              show upd t3 (fr + 2) (t3 (fr + 2) - 1) (fr + 2) = m
              rw [upd_eq]
              show upd t2 (fr + 1) _ (fr + 2) - 1 = m
              rw [upd_ne _ _ _ _ (ne_off fr (nelit 2 1 rfl)), d2, hD]
              rfl
            have a4 : t4 fr = w' := by
              show upd t3 (fr + 2) _ fr = w'
              rw [upd_ne _ _ _ _ (fun e => ne_off fr (nelit 0 2 rfl) (by rw [Nat.add_zero]; exact e))]
              show upd t2 (fr + 1) _ fr = w'
              rw [upd_ne _ _ _ _ (fun e => ne_off fr (nelit 0 1 rfl) (by rw [Nat.add_zero]; exact e))]
              rw [h2A, h1T]
            have fr4 : ∀ q, q < fr → t4 q = s q := fun q hq => by
              show upd t3 (fr + 2) _ q = s q
              rw [upd_ne _ _ _ _ (lt_ne hq 2)]
              show upd t2 (fr + 1) _ q = s q
              rw [upd_ne _ _ _ _ (lt_ne hq 1), f2 q (fun e => Nat.lt_irrefl _ (e ▸ hq)) (lt_ne hq 4),
                f1 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right fr 4)) (lt_ne hq 3), hfr q hq]
            have inv4 : Ev (.prec f g) (t4 (fr + 1) :: rd s rest) (t4 fr) := by rw [c4, a4]; exact hw'
            have ck4 : t4 (fr + 1) + m = K := by rw [c4]; exact hK
            match prec_loop f g IHg rest fr hr s n K d m t4 dd4 ck4 inv4 fr4 with
            | ⟨t', r', h', f'⟩ =>
              exact ⟨t', .loopS (fun e => Nat.noConfusion (hD.symm.trans e)) rb r', h', f'⟩

theorem evL_nil {a bs : List Nat} : EvL [] a bs → bs = []
  | .nil _ => rfl

theorem lt4 (fr : Nat) (i : Nat) (h : Nat.ble (i + 1) 4 = true) : fr + i < fr + 4 := offlt fr (ltlit i 4 h)

/-- primitive recursion is compiled correctly -/
theorem prec_cor (f g : MR) (IHf : Spec f) (IHg : Spec g) (x : Nat) (rest : List Nat) (o fr : Nat) (s : Store) (n : Nat)
    (d : Ev (.prec f g) (rd s (x :: rest)) n) (hl : Low (x :: rest) fr) (ho : o < fr) (_ : o ∉ x :: rest) :
    ∃ s', Run (comp (.prec f g) (x :: rest) o fr) s s' ∧ s' o = n ∧ ∀ q, q < fr → q ≠ o → s' q = s q := by
  have hx : x < fr := hl x (.head _)
  have hr : Low rest fr := fun y m => hl y (.tail _ m)
  have d0 : Ev (.prec f g) ((0 + s x) :: rd s rest) n := by rw [Nat.zero_add]; exact d
  match prec_down (s x) 0 n d0 with
  | ⟨w0, hw0⟩ =>
    match IHf rest fr (fr + 4) s w0 (prec_base hw0) (low_mono hr (Nat.le_add_right fr 4))
        (by have := lt4 fr 0 rfl; rw [Nat.add_zero] at this; exact this)
        (not_mem_low hr fr (Nat.le_refl fr)) with
    | ⟨s1, r1, h1, f1⟩ =>
      match clear_ex (fr + 1) s1 with
      | ⟨s2, r2, h2, f2⟩ =>
        have hx1 : x ≠ fr + 1 := lt_ne hx 1
        match copy_spec x (fr + 2) (fr + 3) (lt_ne hx 2) (lt_ne hx 3) (ne_off fr (nelit 2 3 rfl)) s2 with
        | ⟨s3, r3, h3, _, _, f3⟩ =>
          have e2x : s2 x = s x := (f2 x hx1).trans (f1 x (Nat.lt_of_lt_of_le hx (Nat.le_add_right fr 4))
            (fun e => Nat.lt_irrefl _ (e ▸ hx)))
          have e3C : s3 (fr + 1) = 0 := (f3 _ (ne_off fr (nelit 1 2 rfl)) (ne_off fr (nelit 1 3 rfl))).trans h2
          have e3A : s3 fr = w0 := by
            have a := f3 fr (fun e => ne_off fr (nelit 0 2 rfl) (by rw [Nat.add_zero]; exact e))
              (fun e => ne_off fr (nelit 0 3 rfl) (by rw [Nat.add_zero]; exact e))
            have b := f2 fr (fun e => ne_off fr (nelit 0 1 rfl) (by rw [Nat.add_zero]; exact e))
            rw [a, b, h1]
          have f3s : ∀ q, q < fr → s3 q = s q := fun q hq => by
            rw [f3 q (lt_ne hq 2) (lt_ne hq 3), f2 q (lt_ne hq 1),
              f1 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right fr 4)) (fun e => Nat.lt_irrefl _ (e ▸ hq))]
          have hev : Ev (.prec f g) (s3 (fr + 1) :: rd s rest) (s3 fr) := by rw [e3C, e3A]; exact hw0
          have hCK : s3 (fr + 1) + s x = s x := by rw [e3C, Nat.zero_add]
          match prec_loop f g IHg rest fr hr s n (s x) d (s x) s3 (h3.trans e2x) hCK hev f3s with
          | ⟨s4, r4, h4, f4⟩ =>
            match copy_spec fr o (fr + 4) (fun e => Nat.lt_irrefl _ (e ▸ ho))
                (fun e => ne_off fr (nelit 0 4 rfl) (by rw [Nat.add_zero]; exact e))
                (fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ho (e ▸ Nat.le_add_right fr 4))) s4 with
            | ⟨s5, r5, h5, _, _, f5⟩ =>
              exact ⟨s5, .seq r1 (.seq r2 (.seq r3 (.seq r4 r5))), h5.trans h4,
                fun q hq qo => (f5 q qo (lt_ne hq 4)).trans (f4 q hq)⟩

/-- the minimisation loop -/
theorem mu_loop (f : MR) (IHf : Spec f) (ins : List Nat) (fr : Nat) (hl : Low ins fr) (s : Store)
    (args : List Nat) (ha : rd s ins = args) :
    {j n : Nat} → MuS f args j n → (t : Store) → t fr = j → (∃ v, Ev f (j :: args) v ∧ t (fr + 1) = v) →
    (∀ q, q < fr → t q = s q) →
    ∃ t', Run (.loop (fr + 1) (.seq (.inc fr) (comp f (fr :: ins) (fr + 1) (fr + 2)))) t t' ∧ t' fr = n ∧
      ∀ q, q < fr → t' q = s q
  | _, _, .stop e, t, hJ, ⟨v, ev, hv⟩, hfr => by
    have v0 : v = 0 := ev_det ev e
    exact ⟨t, .loopZ (hv.trans v0), hJ, hfr⟩
  | j, _, .next e m, t, hJ, ⟨v, ev, hv⟩, hfr => by
    have vi := ev_det ev e
    let t1 := upd t fr (t fr + 1)
    have t1J : t1 fr = j + 1 := by show upd t fr _ fr = _; rw [upd_eq, hJ]
    have t1s : ∀ q, q < fr → t1 q = s q := fun q hq => by
      show upd t fr _ q = s q
      rw [upd_ne _ _ _ _ (fun e => Nat.lt_irrefl _ (e ▸ hq)), hfr q hq]
    match mu_head m with
    | ⟨v', ev'⟩ =>
      have hrd : rd t1 (fr :: ins) = (j + 1) :: args := by
        show t1 fr :: rd t1 ins = _
        rw [t1J, rd_frame ins fr hl s t1 t1s, ha]
      have hl2 : Low (fr :: ins) (fr + 2) :=
        low_cons (by have := offlt fr (ltlit 0 2 rfl); rw [Nat.add_zero] at this; exact this)
          (low_mono hl (Nat.le_add_right fr 2))
      have hn2 : fr + 1 ∉ fr :: ins := fun mm => (mem_cons' mm).elim
        (fun e => ne_off fr (nelit 1 0 rfl) (by rw [Nat.add_zero]; exact e))
        (fun mm => not_mem_low hl (fr + 1) (Nat.le_add_right fr 1) mm)
      match IHf (fr :: ins) (fr + 1) (fr + 2) t1 v' (by rw [hrd]; exact ev') hl2 (offlt fr (ltlit 1 2 rfl)) hn2 with
      | ⟨t2, r2, h2, f2⟩ =>
        have t2J : t2 fr = j + 1 := by
          rw [f2 fr (by have := offlt fr (ltlit 0 2 rfl); rw [Nat.add_zero] at this; exact this)
            (fun e => ne_off fr (nelit 0 1 rfl) (by rw [Nat.add_zero]; exact e)), t1J]
        have t2s : ∀ q, q < fr → t2 q = s q := fun q hq => by
          rw [f2 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right fr 2)) (lt_ne hq 1), t1s q hq]
        match mu_loop f IHf ins fr hl s args ha m t2 t2J ⟨v', ev', h2⟩ t2s with
        | ⟨t', r', h', f'⟩ =>
          exact ⟨t', .loopS (fun e => Nat.noConfusion (vi.symm.trans (hv.symm.trans e))) (.seq .inc r2) r', h', f'⟩

/-- minimisation is compiled correctly -/
theorem mu_cor (f : MR) (IHf : Spec f) (ins : List Nat) (o fr : Nat) (s : Store) (n : Nat)
    (d : Ev (.mu f) (rd s ins) n) (hl : Low ins fr) (ho : o < fr) (_ : o ∉ ins) :
    ∃ s', Run (comp (.mu f) ins o fr) s s' ∧ s' o = n ∧ ∀ q, q < fr → q ≠ o → s' q = s q := by
  have ms := inv_mu d rfl
  match clear_ex fr s with
  | ⟨s1, r1, h1, f1⟩ =>
    have s1s : ∀ q, q < fr → s1 q = s q := fun q hq => f1 q (fun e => Nat.lt_irrefl _ (e ▸ hq))
    match mu_head ms with
    | ⟨v0, ev0⟩ =>
      have hrd : rd s1 (fr :: ins) = 0 :: rd s ins := by
        show s1 fr :: rd s1 ins = _
        rw [h1, rd_frame ins fr hl s s1 s1s]
      have hl2 : Low (fr :: ins) (fr + 2) :=
        low_cons (by have := offlt fr (ltlit 0 2 rfl); rw [Nat.add_zero] at this; exact this)
          (low_mono hl (Nat.le_add_right fr 2))
      have hn2 : fr + 1 ∉ fr :: ins := fun mm => (mem_cons' mm).elim
        (fun e => ne_off fr (nelit 1 0 rfl) (by rw [Nat.add_zero]; exact e))
        (fun mm => not_mem_low hl (fr + 1) (Nat.le_add_right fr 1) mm)
      match IHf (fr :: ins) (fr + 1) (fr + 2) s1 v0 (by rw [hrd]; exact ev0) hl2 (offlt fr (ltlit 1 2 rfl)) hn2 with
      | ⟨s2, r2, h2, f2⟩ =>
        have s2J : s2 fr = 0 := by
          rw [f2 fr (by have := offlt fr (ltlit 0 2 rfl); rw [Nat.add_zero] at this; exact this)
            (fun e => ne_off fr (nelit 0 1 rfl) (by rw [Nat.add_zero]; exact e)), h1]
        have s2s : ∀ q, q < fr → s2 q = s q := fun q hq => by
          rw [f2 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right fr 2)) (lt_ne hq 1), s1s q hq]
        match mu_loop f IHf ins fr hl s (rd s ins) rfl ms s2 s2J ⟨v0, ev0, h2⟩ s2s with
        | ⟨s3, r3, h3, f3⟩ =>
          match copy_spec fr o (fr + 2) (fun e => Nat.lt_irrefl _ (e ▸ ho))
              (fun e => ne_off fr (nelit 0 2 rfl) (by rw [Nat.add_zero]; exact e))
              (fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ho (e ▸ Nat.le_add_right fr 2))) s3 with
          | ⟨s4, r4, h4, _, _, f4⟩ =>
            exact ⟨s4, .seq r1 (.seq r2 (.seq r3 r4)), h4.trans h3,
              fun q hq qo => (f4 q qo (lt_ne hq 2)).trans (f3 q hq)⟩

mutual
/-- correctness of the compiler -/
theorem cor : (h : MR) → Spec h
  | .zero => fun ins o fr s n d _ _ _ => match clear_ex o s with
    | ⟨s', r, h0, hf⟩ => ⟨s', r, h0.trans (inv_zero d rfl).symm, fun q _ qo => hf q qo⟩
  | .succ => fun ins o fr s n d hl ho hn => match cp_spec ins 0 o fr s hl ho hn with
    | ⟨s1, r1, h1, f1⟩ => ⟨upd s1 o (s1 o + 1), .seq r1 .inc, by rw [upd_eq, h1, inv_succ d rfl],
        fun q hq qo => by rw [upd_ne _ _ _ _ qo, f1 q hq qo]⟩
  | .proj i => fun ins o fr s n d hl ho hn => match cp_spec ins i o fr s hl ho hn with
    | ⟨s1, r1, h1, f1⟩ => ⟨s1, r1, h1.trans (inv_proj d rfl).symm, f1⟩
  | .comp f gs => fun ins o fr s n d hl ho _ => match inv_comp d rfl with
    | ⟨bs, l, e⟩ => match corL gs ins fr (fr + gs.length) s bs l hl (Nat.le_refl _) with
      | ⟨s1, r1, h1, f1⟩ =>
        match cor f (outsFrom fr gs.length) o (fr + gs.length) s1 n (by rw [h1]; exact e) (low_outs fr gs.length)
            (Nat.lt_of_lt_of_le ho (Nat.le_add_right fr _))
            (fun m => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ho (outs_ge fr _ o m))) with
        | ⟨s2, r2, h2, f2⟩ => ⟨s2, .seq r1 r2, h2, fun q hq qo =>
            (f2 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right fr _)) qo).trans (f1 q hq)⟩
  | .prec f g => fun ins => match ins with
    | [] => fun o fr s n d hl ho hn => match inv_prec d rfl with
      | Or.inl ⟨_, e⟩ => cor f [] o fr s n e hl ho hn
      | Or.inr (Or.inl ⟨_, e, _⟩) => nomatch e
      | Or.inr (Or.inr ⟨_, _, _, e, _, _⟩) => nomatch e
    | x :: rest => fun o fr s n d hl ho hn => prec_cor f g (cor f) (cor g) x rest o fr s n d hl ho hn
  | .mu f => fun ins o fr s n d hl ho hn => mu_cor f (cor f) ins o fr s n d hl ho hn
theorem corL : (gs : List MR) → ∀ (ins : List Nat) (k b : Nat) (s : Store) (bs : List Nat),
    EvL gs (rd s ins) bs → Low ins k → k + gs.length ≤ b →
    ∃ s', Run (compL gs ins k b) s s' ∧ rd s' (outsFrom k gs.length) = bs ∧ ∀ q, q < k → s' q = s q
  | [] => fun _ k b s bs l _ hb => match clear_ex b s with
      | ⟨s', r, _, hf⟩ => ⟨s', r, (evL_nil l).symm, fun q hq => hf q (fun e' => Nat.lt_irrefl _
          (Nat.lt_of_lt_of_le hq (e' ▸ (show k ≤ b from hb))))⟩
  | g :: gs => fun ins k b s bs l hl hb => match invL l with
    | Or.inl ⟨e, _⟩ => nomatch e
    | Or.inr ⟨b0, bs', e, ev, l'⟩ =>
      have hkb : k < b := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k gs.length)) hb
      match cor g ins k b s b0 ev (low_mono hl (Nat.le_of_lt hkb)) hkb (not_mem_low hl k (Nat.le_refl k)) with
      | ⟨s1, r1, h1, f1⟩ =>
        have hrd : rd s1 ins = rd s ins := rd_frame ins k hl s s1 (fun q hq =>
          f1 q (Nat.lt_trans hq hkb) (fun e => Nat.lt_irrefl _ (e ▸ hq)))
        match corL gs ins (k + 1) b s1 bs' (by rw [hrd]; exact l') (low_mono hl (Nat.le_succ k))
            (by rw [Nat.succ_add]; exact hb) with
        | ⟨s2, r2, h2, f2⟩ => ⟨s2, .seq r1 r2, by
            show s2 k :: rd s2 (outsFrom (k + 1) gs.length) = bs
            rw [h2, f2 k (Nat.lt_succ_self k), h1, e],
          fun q hq => (f2 q (Nat.lt_trans hq (Nat.lt_succ_self k))).trans
            (f1 q (Nat.lt_trans hq hkb) (fun e => Nat.lt_irrefl _ (e ▸ hq)))⟩
end

/-- every μ-recursive function of arity k is computed by a register machine: inputs in registers
  0, …, k-1, output in register k, scratch above -/
theorem mu_to_register (h : MR) (k : Nat) (s : Store) (n : Nat) (d : Ev h (rd s (outsFrom 0 k)) n) :
    ∃ s', Run (comp h (outsFrom 0 k) k (k + 1)) s s' ∧ s' k = n ∧ ∀ q, q < k → s' q = s q :=
  have hl : Low (outsFrom 0 k) (k + 1) := low_mono (by have := low_outs 0 k; rw [Nat.zero_add] at this; exact this)
    (Nat.le_succ k)
  have hn : k ∉ outsFrom 0 k := not_mem_low (by have := low_outs 0 k; rw [Nat.zero_add] at this; exact this) k
    (Nat.le_refl k)
  match cor h (outsFrom 0 k) k (k + 1) s n d hl (Nat.lt_succ_self k) hn with
  | ⟨s', r, h1, f1⟩ => ⟨s', r, h1, fun q hq => f1 q (Nat.lt_trans hq (Nat.lt_succ_self k))
      (fun e => Nat.lt_irrefl _ (e ▸ hq))⟩

end RC

end Found

#print axioms Found.RC.cp_spec
#print axioms Found.RC.prec_down
#print axioms Found.RC.prec_step
#print axioms Found.RC.prec_base
#print axioms Found.RC.prec_loop
#print axioms Found.RC.ne_off
#print axioms Found.RC.prec_cor
#print axioms Found.RC.mu_loop
#print axioms Found.RC.mu_cor
#print axioms Found.RC.cor
#print axioms Found.RC.corL
#print axioms Found.RC.mu_to_register
#print axioms Found.RC.rd_frame
#print axioms Found.RC.low_mono
#print axioms Found.RC.low_cons
#print axioms Found.RC.not_mem_low
#print axioms Found.RC.nthR_spec
#print axioms Found.RC.lt_ne
#print axioms Found.RC.add_cancel'
#print axioms Found.RC.low_outs
#print axioms Found.RC.outs_ge
#print axioms Found.RC.mu_head
#print axioms Found.RC.mem_cons'
#print axioms Found.RC.nelit
#print axioms Found.RC.ltlit
#print axioms Found.RC.offlt
#print axioms Found.RC.evL_nil
#print axioms Found.RC.lt4
