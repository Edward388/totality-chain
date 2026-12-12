/-
  ym/BlkDep — T45C-g7c step 8a (lattice layer for reflection positivity): dependence of a polynomial on a set of
  link blocks read off from its variables, and the splitting of a polynomial into (plane part) · (half part).
    blkOK          the variable v lies in a block marked true in S (blocks of size B, as in valOf)
    val_agree      configurations agreeing on S give the same value to every variable of an S-block
    dep_vars       a polynomial whose variables all lie in S-blocks depends only on S
    splitD         each monomial c·m ↦ (c·m|_pl, m|_¬pl)
    peq_split      F ≡ Σ_d d.1 · d.2 over splitD pl F
    vars_split1/2  the variables of d.1 satisfy pl, those of d.2 satisfy ¬pl
  Lean 4 core only, no axioms.
-/
import ym.SiteRP

namespace BlkDep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI Indep SiteRP

/-- v lies in a block marked true (blocks of size B; beyond the list every variable is accepted) -/
def blkOK (B : Nat) : List Bool → Nat → Bool
  | [], _ => true
  | s :: S, v => cond (Nat.blt v B) s (blkOK B S (v - B))

theorem val_agree (B : Nat) : ∀ (S : List Bool) (c c' : List (Nat → Q)) (v : Nat),
    c.length = S.length → c'.length = S.length → agree S c c' → blkOK B S v = true → valOf B c v = valOf B c' v
  | [], c, c', _, hc, hc', _, _ => by
    cases c with
    | nil =>
      cases c' with
      | nil => rfl
      | cons _ _ => exact Nat.noConfusion hc'
    | cons _ _ => exact Nat.noConfusion hc
  | s :: S, c, c', v, hc, hc', a, hb => by
    cases c with
    | nil => exact Nat.noConfusion hc
    | cons σ c =>
      cases c' with
      | nil => exact Nat.noConfusion hc'
      | cons σ' c' =>
        show cond (Nat.blt v B) (σ v) (valOf B c (v - B)) = cond (Nat.blt v B) (σ' v) (valOf B c' (v - B))
        have hb' : cond (Nat.blt v B) s (blkOK B S (v - B)) = true := hb
        cases e : Nat.blt v B with
        | true =>
          rw [e] at hb'
          have h0 : getO (σ :: c) 0 = getO (σ' :: c') 0 := a 0 hb'
          have h1 : σ = σ' := Option.some.inj h0
          rw [h1]; rfl
        | false =>
          rw [e] at hb'
          exact val_agree B S c c' (v - B) (Nat.succ.inj hc) (Nat.succ.inj hc') (fun l hl => a (l + 1) hl) hb'

theorem evMono_on (f g : Nat → Q) : ∀ m : List Nat, (∀ v, v ∈ m → f v = g v) → evMono f m = evMono g m
  | [], _ => rfl
  | v :: m, e => by
    show mulQ (f v) (evMono f m) = mulQ (g v) (evMono g m)
    rw [e v (List.Mem.head _), evMono_on f g m (fun w hw => e w (List.Mem.tail _ hw))]

theorem evP_on (f g : Nat → Q) : ∀ F : MP, (∀ t, t ∈ F → ∀ v, v ∈ t.2 → f v = g v) → evP f F = evP g F
  | [], _ => rfl
  | (c, m) :: r, e => by
    show addQ (mulQ c (evMono f m)) (evP f r) = addQ (mulQ c (evMono g m)) (evP g r)
    rw [evMono_on f g m (e (c, m) (List.Mem.head _)), evP_on f g r (fun t ht => e t (List.Mem.tail _ ht))]

/-- **a polynomial in the variables of S-blocks depends only on S** -/
theorem dep_vars (N n : Nat) (S : List Bool) (hS : S.length = n) (F : MP)
    (hF : ∀ t, t ∈ F → ∀ v, v ∈ t.2 → blkOK (2 * N * N) S v = true) : depOnN n S (evC N F) :=
  fun c c' hc hc' a => evP_on _ _ F (fun t ht v hv =>
    val_agree (2 * N * N) S c c' v (hc.trans hS.symm) (hc'.trans hS.symm) a (hF t ht v hv))

/-! ## splitting the monomials -/

def splitD (pl : Nat → Bool) (F : MP) : List (MP × MP) :=
  F.map (fun t => ([(t.1, t.2.filter pl)], [(oneQ, t.2.filter (fun v => !pl v))]))

theorem ev_splitM (pl : Nat → Bool) (ρ : Nat → Q) : ∀ m : List Nat,
    evMono ρ m = mulQ (evMono ρ (m.filter pl)) (evMono ρ (m.filter (fun v => !pl v)))
  | [] => by show ratR.one = ratR.mul ratR.one ratR.one; lib_ring
  | a :: m => by
    have ih := ev_splitM pl ρ m
    cases h : pl a with
    | true =>
      rw [filter_cons_t m h, filter_cons_f (p := fun v => !pl v) m (by show (!pl a) = false; rw [h]; try rfl)]
      show ratR.mul (ρ a) (evMono ρ m) = ratR.mul (ratR.mul (ρ a) (evMono ρ (m.filter pl))) (evMono ρ (m.filter (fun v => !pl v)))
      rw [ih]
      generalize evMono ρ (m.filter pl) = x
      generalize evMono ρ (m.filter (fun v => !pl v)) = y
      show ratR.mul (ρ a) (ratR.mul x y) = ratR.mul (ratR.mul (ρ a) x) y
      lib_ring
    | false =>
      rw [filter_cons_f m h, filter_cons_t (p := fun v => !pl v) m (by show (!pl a) = true; rw [h]; try rfl)]
      show ratR.mul (ρ a) (evMono ρ m) = ratR.mul (evMono ρ (m.filter pl)) (ratR.mul (ρ a) (evMono ρ (m.filter (fun v => !pl v))))
      rw [ih]
      generalize evMono ρ (m.filter pl) = x
      generalize evMono ρ (m.filter (fun v => !pl v)) = y
      show ratR.mul (ρ a) (ratR.mul x y) = ratR.mul x (ratR.mul (ρ a) y)
      lib_ring

/-- **F ≡ Σ (plane part) · (half part)** -/
theorem peq_split (pl : Nat → Bool) : ∀ F : MP, PEq F (sumP (fun d => mpMul d.1 d.2) (splitD pl F))
  | [] => fun _ => rfl
  | (c, m) :: r => fun ρ => by
    show evP ρ ((c, m) :: r) = evP ρ (mpAdd (mpMul [(c, m.filter pl)] [(oneQ, m.filter (fun v => !pl v))])
      (sumP (fun d => mpMul d.1 d.2) (splitD pl r)))
    rw [evP_add, evP_mul, ← peq_split pl r ρ]
    show addQ (mulQ c (evMono ρ m)) (evP ρ r) =
      ratR.add (ratR.mul (ratR.add (ratR.mul c (evMono ρ (m.filter pl))) ratR.zero)
        (ratR.add (ratR.mul ratR.one (evMono ρ (m.filter (fun v => !pl v)))) ratR.zero)) (evP ρ r)
    rw [ev_splitM pl ρ m]
    generalize evMono ρ (m.filter pl) = x
    generalize evMono ρ (m.filter (fun v => !pl v)) = y
    generalize evP ρ r = z
    show ratR.add (ratR.mul c (ratR.mul x y)) z = _
    lib_ring

theorem mem_filter_p (p : Nat → Bool) : ∀ (m : List Nat) (v : Nat), v ∈ m.filter p → p v = true
  | [], _, hv => nomatch hv
  | a :: m, v, hv => by
    cases h : p a with
    | true =>
      rw [filter_cons_t m h] at hv
      cases hv with
      | head => exact h
      | tail _ hv' => exact mem_filter_p p m v hv'
    | false =>
      rw [filter_cons_f m h] at hv
      exact mem_filter_p p m v hv

theorem mem_filter_m (p : Nat → Bool) : ∀ (m : List Nat) (v : Nat), v ∈ m.filter p → v ∈ m
  | [], _, hv => nomatch hv
  | a :: m, v, hv => by
    cases h : p a with
    | true =>
      rw [filter_cons_t m h] at hv
      cases hv with
      | head => exact List.Mem.head _
      | tail _ hv' => exact List.Mem.tail _ (mem_filter_m p m v hv')
    | false =>
      rw [filter_cons_f m h] at hv
      exact List.Mem.tail _ (mem_filter_m p m v hv)

theorem mem_split (pl : Nat → Bool) : ∀ (F : MP) (d : MP × MP), d ∈ splitD pl F →
    ∃ c m, (c, m) ∈ F ∧ d = ([(c, m.filter pl)], [(oneQ, m.filter (fun v => !pl v))])
  | [], _, hd => nomatch hd
  | (c, m) :: r, d, hd => by
    change d ∈ ([(c, m.filter pl)], [(oneQ, m.filter (fun v => !pl v))]) :: splitD pl r at hd
    cases hd with
    | head => exact ⟨c, m, List.Mem.head _, rfl⟩
    | tail _ hd' =>
      obtain ⟨c', m', hm, e⟩ := mem_split pl r d hd'
      exact ⟨c', m', List.Mem.tail _ hm, e⟩

theorem vars_single (c : Q) (m : List Nat) (P : Nat → Prop) (hm : ∀ v, v ∈ m → P v) :
    ∀ t, t ∈ ([(c, m)] : MP) → ∀ v, v ∈ t.2 → P v := fun t ht v hv => by
  cases ht with
  | head => exact hm v hv
  | tail _ h => exact nomatch h

/-- the variables of the plane part satisfy pl and occur in F -/
theorem vars_split1 (pl : Nat → Bool) (F : MP) (d : MP × MP) (hd : d ∈ splitD pl F) :
    ∃ m, (∃ c, (c, m) ∈ F) ∧ ∀ t, t ∈ d.1 → ∀ v, v ∈ t.2 → pl v = true ∧ v ∈ m := by
  obtain ⟨c, m, hm, rfl⟩ := mem_split pl F d hd
  exact ⟨m, ⟨c, hm⟩, vars_single c _ _ (fun v hv => ⟨mem_filter_p pl m v hv, mem_filter_m pl m v hv⟩)⟩

/-- the variables of the half part satisfy ¬pl and occur in F -/
theorem vars_split2 (pl : Nat → Bool) (F : MP) (d : MP × MP) (hd : d ∈ splitD pl F) :
    ∃ m, (∃ c, (c, m) ∈ F) ∧ ∀ t, t ∈ d.2 → ∀ v, v ∈ t.2 → pl v = false ∧ v ∈ m := by
  obtain ⟨c, m, hm, rfl⟩ := mem_split pl F d hd
  refine ⟨m, ⟨c, hm⟩, vars_single oneQ _ _ (fun v hv => ⟨?_, mem_filter_m _ m v hv⟩)⟩
  have h : (!pl v) = true := mem_filter_p (fun v => !pl v) m v hv
  cases e : pl v with
  | false => rfl
  | true => rw [e] at h; exact Bool.noConfusion (show false = true from h)

end BlkDep

#print axioms BlkDep.val_agree
#print axioms BlkDep.evP_on
#print axioms BlkDep.dep_vars
#print axioms BlkDep.ev_splitM
#print axioms BlkDep.peq_split
#print axioms BlkDep.mem_filter_p
#print axioms BlkDep.mem_split
#print axioms BlkDep.vars_split1
#print axioms BlkDep.vars_split2
