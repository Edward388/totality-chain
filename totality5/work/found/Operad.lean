/-
  T193 line. found/Operad — (planar) operads as a point, in the
  partial-composition presentation: operations with arities, a unit of
  arity 1, and F ∘ᵢ G of arity |F| + |G| - 1, subject to the unit laws and
  the sequential and parallel associativity laws.
  * The endomorphism operad End X (operations = functions on lists of
    inputs, F ∘ᵢ G plugs G into the i-th input) satisfies all the laws,
    up to agreement on inputs of the right length.
  * An algebra of an operad on X is a law-preserving map into End X.
  Own list toolkit (append, take, drop, length) proved by structural
  recursion, since the core list lemmas use propext.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import lib.Semi

namespace Found

namespace Opd

variable {X : Type}

def app : List X → List X → List X
  | [], l => l
  | a :: k, l => a :: app k l

def len : List X → Nat
  | [] => 0
  | _ :: l => len l + 1

def tk : Nat → List X → List X
  | 0, [] => []
  | 0, _ :: _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: tk n l

def dr : Nat → List X → List X
  | 0, [] => []
  | 0, a :: l => a :: l
  | _ + 1, [] => []
  | n + 1, _ :: l => dr n l

theorem app_nil : (l : List X) → app l [] = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (app_nil l)

theorem app_assoc : (a b c : List X) → app (app a b) c = app a (app b c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (app_assoc a b c)

theorem tk_zero : (l : List X) → tk 0 l = []
  | [] => rfl
  | _ :: _ => rfl

theorem dr_zero : (l : List X) → dr 0 l = l
  | [] => rfl
  | _ :: _ => rfl

theorem tk_nil : (n : Nat) → tk n ([] : List X) = []
  | 0 => rfl
  | _ + 1 => rfl

theorem dr_nil : (n : Nat) → dr n ([] : List X) = []
  | 0 => rfl
  | _ + 1 => rfl

theorem tk_app : (a r : List X) → (k : Nat) → tk (len a + k) (app a r) = app a (tk k r)
  | [], r, k => by
    show tk (0 + k) r = tk k r
    rw [Nat.zero_add]
  | x :: a, r, k => by
    show tk (len a + 1 + k) (x :: app a r) = x :: app a (tk k r)
    rw [Nat.succ_add]
    exact congrArg (x :: ·) (tk_app a r k)

theorem dr_app : (a r : List X) → (k : Nat) → dr (len a + k) (app a r) = dr k r
  | [], r, k => by
    show dr (0 + k) r = dr k r
    rw [Nat.zero_add]
  | x :: a, r, k => by
    show dr (len a + 1 + k) (x :: app a r) = dr k r
    rw [Nat.succ_add]
    exact dr_app a r k

theorem tk_app0 (a r : List X) : tk (len a) (app a r) = a := by
  have := tk_app a r 0
  rw [Nat.add_zero, tk_zero, app_nil] at this
  exact this

theorem dr_app0 (a r : List X) : dr (len a) (app a r) = r := by
  have := dr_app a r 0
  rw [Nat.add_zero, dr_zero] at this
  exact this

theorem tk_add : (i j : Nat) → (l : List X) → tk (i + j) l = app (tk i l) (tk j (dr i l))
  | 0, j, l => by rw [Nat.zero_add, tk_zero, dr_zero]; rfl
  | i + 1, j, [] => by rw [Nat.succ_add, tk_nil, tk_nil, dr_nil, tk_nil]; rfl
  | i + 1, j, a :: l => by
    rw [Nat.succ_add]
    exact congrArg (a :: ·) (tk_add i j l)

theorem dr_add : (i j : Nat) → (l : List X) → dr (i + j) l = dr j (dr i l)
  | 0, j, l => by rw [Nat.zero_add, dr_zero]
  | i + 1, j, [] => by rw [Nat.succ_add, dr_nil, dr_nil, dr_nil]
  | i + 1, j, _ :: l => by
    rw [Nat.succ_add]
    exact dr_add i j l

theorem len_tk : (i : Nat) → (l : List X) → i ≤ len l → len (tk i l) = i
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, _ :: l, h => congrArg (· + 1) (len_tk i l (Nat.le_of_succ_le_succ h))

theorem len_dr : (i m : Nat) → (l : List X) → len l = i + m → len (dr i l) = m
  | 0, m, [], h => h.trans (Nat.zero_add m)
  | 0, m, _ :: _, h => h.trans (Nat.zero_add m)
  | i + 1, m, [], h => Nat.noConfusion ((Nat.succ_add i m).symm.trans h.symm)
  | i + 1, m, _ :: l, h => len_dr i m l (Nat.succ.inj (h.trans (Nat.succ_add i m)))

theorem tk_len : (l : List X) → tk (len l) l = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (tk_len l)

theorem tk_tk : (i k : Nat) → (l : List X) → tk i (tk (i + k) l) = tk i l
  | 0, _, l => by rw [tk_zero, tk_zero]
  | i + 1, k, [] => by rw [tk_nil, tk_nil]
  | i + 1, k, a :: l => by
    rw [Nat.succ_add]
    exact congrArg (a :: ·) (tk_tk i k l)

theorem dr_tk : (i k : Nat) → (l : List X) → dr i (tk (i + k) l) = tk k (dr i l)
  | 0, k, l => by rw [Nat.zero_add, dr_zero, dr_zero]
  | i + 1, k, [] => by rw [tk_nil, dr_nil, tk_nil]
  | i + 1, k, _ :: l => by
    rw [Nat.succ_add]
    exact dr_tk i k l

def hd (x0 : X) : List X → X
  | [] => x0
  | a :: _ => a

theorem split (x0 : X) : (i : Nat) → (xs : List X) → i < len xs →
    app (tk i xs) (hd x0 (tk 1 (dr i xs)) :: dr (i + 1) xs) = xs
  | 0, [], h => absurd h (Nat.not_lt_zero 0)
  | 0, a :: l, _ => by
    show a :: dr 0 l = a :: l
    rw [dr_zero]
  | _ + 1, [], h => absurd h (Nat.not_lt_zero _)
  | i + 1, a :: l, h => congrArg (a :: ·) (split x0 i l (Nat.lt_of_succ_lt_succ h))

/-! ## the endomorphism operad -/

structure Op (X : Type) where
  n : Nat
  f : List X → X

def comp (F G : Op X) (i : Nat) : Op X :=
  ⟨Nat.pred (G.n + F.n), fun xs => F.f (app (tk i xs) (G.f (tk G.n (dr i xs)) :: dr (i + G.n) xs))⟩

def unit (x0 : X) : Op X := ⟨1, hd x0⟩

def Eqv (F G : Op X) : Prop := F.n = G.n ∧ ∀ xs, len xs = F.n → F.f xs = G.f xs

theorem eqv_refl (F : Op X) : Eqv F F := ⟨rfl, fun _ _ => rfl⟩
theorem eqv_symm {F G : Op X} (h : Eqv F G) : Eqv G F := ⟨h.1.symm, fun xs hx => (h.2 xs (hx.trans h.1.symm)).symm⟩
theorem eqv_trans {F G H : Op X} (h : Eqv F G) (k : Eqv G H) : Eqv F H :=
  ⟨h.1.trans k.1, fun xs hx => (h.2 xs hx).trans (k.2 xs (hx.trans h.1))⟩

theorem unit_left (x0 : X) (G : Op X) : Eqv (comp (unit x0) G 0) G :=
  ⟨rfl, fun xs hx => by
    show hd x0 (app (tk 0 xs) (G.f (tk G.n (dr 0 xs)) :: dr (0 + G.n) xs)) = G.f xs
    have hx' : len xs = G.n := hx
    rw [tk_zero, dr_zero, ← hx', tk_len]
    rfl⟩

theorem pred_one_add (n : Nat) : Nat.pred (1 + n) = n := by
  rw [Nat.add_comm]
  rfl

theorem unit_right (x0 : X) (F : Op X) (i : Nat) (hi : i < F.n) : Eqv (comp F (unit x0) i) F :=
  ⟨pred_one_add F.n, fun xs hx => by
    have hx' : len xs = F.n := hx.trans (pred_one_add F.n)
    show F.f (app (tk i xs) (hd x0 (tk 1 (dr i xs)) :: dr (i + 1) xs)) = F.f xs
    rw [split x0 i xs (hx' ▸ hi)]⟩

theorem tk_app' (a r : List X) (k m : Nat) (h : len a = k) : tk (k + m) (app a r) = app a (tk m r) :=
  h ▸ tk_app a r m
theorem dr_app' (a r : List X) (k m : Nat) (h : len a = k) : dr (k + m) (app a r) = dr m r :=
  h ▸ dr_app a r m
theorem tk_app0' (a r : List X) (k : Nat) (h : len a = k) : tk k (app a r) = a := h ▸ tk_app0 a r
theorem dr_app0' (a r : List X) (k : Nat) (h : len a = k) : dr k (app a r) = r := h ▸ dr_app0 a r

theorem le_ex : {a b : Nat} → a ≤ b → ∃ r, b = a + r
  | _, _, .refl => ⟨0, rfl⟩
  | _, _, .step h => match le_ex h with
    | ⟨r, e⟩ => ⟨r + 1, by rw [e]; rfl⟩

/-- sequential associativity: (F ∘ᵢ G) ∘ᵢ₊ⱼ H ≈ F ∘ᵢ (G ∘ⱼ H) -/
theorem seq_assoc (F G H : Op X) (i j : Nat) (hi : i < F.n) (hj : j < G.n) :
    Eqv (comp (comp F G i) H (i + j)) (comp F (comp G H j) i) := by
  cases F with
  | mk fn ff => cases G with
    | mk gn gf => cases H with
      | mk hn hf =>
        cases fn with
        | zero => exact absurd hi (Nat.not_lt_zero _)
        | succ p => cases gn with
          | zero => exact absurd hj (Nat.not_lt_zero _)
          | succ q =>
            obtain ⟨s, hs⟩ := le_ex (Nat.le_of_lt_succ hi)
            obtain ⟨r, hr⟩ := le_ex (Nat.le_of_lt_succ hj)
            subst hs hr
            refine ⟨?_, fun xs hx => ?_⟩
            · show Nat.pred (hn + Nat.pred (j + r + 1 + (i + s + 1))) = Nat.pred (Nat.pred (hn + (j + r + 1)) + (i + s + 1))
              have e : j + r + 1 + (i + s + 1) = (j + r + 1 + (i + s)) + 1 := rfl
              rw [e]
              show Nat.pred (hn + (j + r + 1 + (i + s))) = hn + (j + r) + (i + s)
              have e2 : hn + (j + r + 1 + (i + s)) = (hn + (j + r) + (i + s)) + 1 := by lib_nat
              rw [e2]
              rfl
            · have e2 : hn + (j + r + 1 + (i + s)) = (hn + (j + r) + (i + s)) + 1 := by lib_nat
              have hx1 : len xs = Nat.pred (hn + (j + r + 1 + (i + s))) := hx
              rw [e2] at hx1
              have hx1' : len xs = hn + (j + r) + (i + s) := hx1
              have hx2 : len xs = i + (s + (hn + (j + r))) := hx1'.trans (by lib_nat)
              have lA : len (tk i xs) = i := len_tk i xs (hx2 ▸ Nat.le_add_right _ _)
              have lD : len (dr i xs) = s + (hn + (j + r)) := len_dr i _ xs hx2
              have lB : len (tk j (dr i xs)) = j :=
                len_tk j _ (by rw [lD, show s + (hn + (j + r)) = j + (s + hn + r) by lib_nat]; exact Nat.le_add_right _ _)
              -- left side
              have hy : app (tk (i + j) xs) (hf (tk hn (dr (i + j) xs)) :: dr (i + j + hn) xs)
                  = app (tk i xs) (app (tk j (dr i xs)) (hf (tk hn (dr (i + j) xs)) :: dr (i + j + hn) xs)) := by
                rw [tk_add, app_assoc]
              show ff (app (tk i _) (gf (tk (j + r + 1) (dr i _)) :: dr (i + (j + r + 1)) _)) = ff (app (tk i xs)
                (gf (app (tk j (tk (hn + (j + r)) (dr i xs))) (hf (tk hn (dr j (tk (hn + (j + r)) (dr i xs))))
                  :: dr (j + hn) (tk (hn + (j + r)) (dr i xs)))) :: dr (i + (hn + (j + r))) xs))
              rw [hy, tk_app0' _ _ i lA, dr_add i (j + r + 1), dr_app0' _ _ i lA]
              have L3 := tk_app' (tk j (dr i xs)) (hf (tk hn (dr (i + j) xs)) :: dr (i + j + hn) xs) j (r + 1) lB
              have L4 := dr_app' (tk j (dr i xs)) (hf (tk hn (dr (i + j) xs)) :: dr (i + j + hn) xs) j (r + 1) lB
              have eA : j + r + 1 = j + (r + 1) := rfl
              rw [eA, L3, L4]
              -- right side
              have z1 : hn + (j + r) = j + (r + hn) := by lib_nat
              have z2 : hn + (j + r) = (j + hn) + r := by lib_nat
              have R1 : tk j (tk (hn + (j + r)) (dr i xs)) = tk j (dr i xs) := by rw [z1, tk_tk]
              have R2 : tk hn (dr j (tk (hn + (j + r)) (dr i xs))) = tk hn (dr (i + j) xs) := by
                rw [z1, dr_tk, Nat.add_comm r hn, tk_tk, dr_add]
              have R3 : dr (j + hn) (tk (hn + (j + r)) (dr i xs)) = tk r (dr (i + j + hn) xs) := by
                rw [z2, dr_tk, ← dr_add, Nat.add_assoc]
              have R4 : dr (i + (hn + (j + r))) xs = dr r (dr (i + j + hn) xs) := by
                rw [← dr_add, show i + (hn + (j + r)) = i + j + hn + r by lib_nat]
              rw [R1, R2, R3, R4]
              rfl

/-- parallel associativity: (F ∘ₖ H) ∘ᵢ G ≈ (F ∘ᵢ G) ∘ₖ' H for i < k, k' = k + |G| - 1 -/
theorem par_assoc (F G H : Op X) (i c : Nat) (hk : i + (c + 1) < F.n) :
    Eqv (comp (comp F H (i + (c + 1))) G i) (comp (comp F G i) H (i + (G.n + c))) := by
  cases F with
  | mk fn ff => cases G with
    | mk gn gf => cases H with
      | mk hn hf =>
        cases fn with
        | zero => exact absurd hk (Nat.not_lt_zero _)
        | succ p =>
          obtain ⟨s, hs⟩ := le_ex (Nat.le_of_lt_succ hk)
          subst hs
          have aL : gn + (hn + (i + (c + 1) + s)) = (gn + hn + i + c + s) + 1 := by lib_nat
          have aR : hn + (gn + (i + (c + 1) + s)) = (gn + hn + i + c + s) + 1 := by lib_nat
          refine ⟨?_, fun xs hx => ?_⟩
          · show Nat.pred (gn + (hn + (i + (c + 1) + s))) = Nat.pred (hn + (gn + (i + (c + 1) + s)))
            rw [aL, aR]
          · have hx1 : len xs = Nat.pred (gn + (hn + (i + (c + 1) + s))) := hx
            rw [aL] at hx1
            have hx1' : len xs = gn + hn + i + c + s := hx1
            have hx2 : len xs = i + (gn + (c + hn + s)) := hx1'.trans (by lib_nat)
            have lA : len (tk i xs) = i := len_tk i xs (hx2 ▸ Nat.le_add_right _ _)
            have lD : len (dr i xs) = gn + (c + hn + s) := len_dr i _ xs hx2
            have l1 : len (tk gn (dr i xs)) = gn := len_tk gn _ (lD ▸ Nat.le_add_right _ _)
            show ff (app (tk (i + (c + 1)) (app (tk i xs) (gf (tk gn (dr i xs)) :: dr (i + gn) xs)))
                (hf (tk hn (dr (i + (c + 1)) (app (tk i xs) (gf (tk gn (dr i xs)) :: dr (i + gn) xs))))
                  :: dr (i + (c + 1) + hn) (app (tk i xs) (gf (tk gn (dr i xs)) :: dr (i + gn) xs))))
              = ff (app (tk i (app (tk (i + (gn + c)) xs) (hf (tk hn (dr (i + (gn + c)) xs)) :: dr (i + (gn + c) + hn) xs)))
                (gf (tk gn (dr i (app (tk (i + (gn + c)) xs) (hf (tk hn (dr (i + (gn + c)) xs)) :: dr (i + (gn + c) + hn) xs))))
                  :: dr (i + gn) (app (tk (i + (gn + c)) xs) (hf (tk hn (dr (i + (gn + c)) xs)) :: dr (i + (gn + c) + hn) xs))))
            -- left side
            have eL : i + (c + 1) + hn = i + ((c + hn) + 1) := by lib_nat
            rw [tk_app' _ _ i (c + 1) lA, dr_app' _ _ i (c + 1) lA, eL, dr_app' _ _ i _ lA]
            -- right side
            have hZ : app (tk (i + (gn + c)) xs) (hf (tk hn (dr (i + (gn + c)) xs)) :: dr (i + (gn + c) + hn) xs)
                = app (tk i xs) (app (tk gn (dr i xs)) (app (tk c (dr gn (dr i xs)))
                    (hf (tk hn (dr (i + (gn + c)) xs)) :: dr (i + (gn + c) + hn) xs))) := by
              rw [tk_add i (gn + c) xs, tk_add gn c (dr i xs), app_assoc, app_assoc]
            have D : ∀ l, dr (i + gn) (app (tk i xs) l) = dr gn l := fun l => by rw [dr_add, dr_app0' _ _ i lA]
            have E2 : dr (i + (gn + c)) xs = dr c (dr gn (dr i xs)) := by rw [dr_add i, dr_add gn]
            have E3 : dr (i + (gn + c) + hn) xs = dr (c + hn) (dr gn (dr i xs)) := by
              rw [show i + (gn + c) + hn = i + (gn + (c + hn)) by lib_nat, dr_add i, dr_add gn]
            rw [hZ, tk_app0' _ _ i lA, D, dr_app0' _ _ i lA, tk_app0' _ _ gn l1, dr_app0' _ _ gn l1, E2, E3, dr_add i gn xs, app_assoc]
            rfl

theorem len_app : (a b : List X) → len (app a b) = len a + len b
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show len (app a b) + 1 = len a + 1 + len b
    rw [len_app a b, Nat.succ_add]

theorem len_tk_eq (n : Nat) (l : List X) (h : len l = n) : len (tk n l) = n := len_tk n l (h ▸ Nat.le_refl _)

/-- composition respects agreement -/
theorem comp_resp {F F' G G' : Op X} (i : Nat) (hi : i < F.n) (hF : Eqv F F') (hG : Eqv G G') :
    Eqv (comp F G i) (comp F' G' i) := by
  cases F with
  | mk fn ff => cases F' with
    | mk fn' ff' => cases G with
      | mk gn gf => cases G' with
        | mk gn' gf' =>
          have e1 : fn = fn' := hF.1
          have e2 : gn = gn' := hG.1
          subst e1 e2
          cases fn with
          | zero => exact absurd hi (Nat.not_lt_zero _)
          | succ p =>
            obtain ⟨s, hs⟩ := le_ex (Nat.le_of_lt_succ hi)
            subst hs
            refine ⟨rfl, fun xs hx => ?_⟩
            have hx1 : len xs = gn + (i + s) := hx
            have hx2 : len xs = i + (gn + s) := hx1.trans (by lib_nat)
            have lA : len (tk i xs) = i := len_tk i xs (hx2 ▸ Nat.le_add_right _ _)
            have lD : len (dr i xs) = gn + s := len_dr i _ xs hx2
            have lG : len (tk gn (dr i xs)) = gn := len_tk gn _ (lD ▸ Nat.le_add_right _ _)
            have lR : len (dr (i + gn) xs) = s := len_dr (i + gn) s xs (hx2.trans (Nat.add_assoc _ _ _).symm)
            show ff (app (tk i xs) (gf (tk gn (dr i xs)) :: dr (i + gn) xs))
              = ff' (app (tk i xs) (gf' (tk gn (dr i xs)) :: dr (i + gn) xs))
            have hg : gf (tk gn (dr i xs)) = gf' (tk gn (dr i xs)) := hG.2 _ lG
            rw [hg]
            refine hF.2 _ ?_
            show len (app (tk i xs) (gf' (tk gn (dr i xs)) :: dr (i + gn) xs)) = i + s + 1
            rw [len_app, lA]
            show i + (len (dr (i + gn) xs) + 1) = i + s + 1
            rw [lR]
            rfl

/-! ## operads and algebras -/

/-- a (planar) operad in the partial-composition presentation -/
structure Operad where
  Op : Type
  ar : Op → Nat
  e : Op
  comp : Op → Op → Nat → Op
  eqv : Op → Op → Prop
  refl : ∀ F, eqv F F
  symm : ∀ {F G}, eqv F G → eqv G F
  trans : ∀ {F G H}, eqv F G → eqv G H → eqv F H
  ar_e : ar e = 1
  ar_comp : ∀ F G i, i < ar F → ar (comp F G i) = Nat.pred (ar G + ar F)
  resp : ∀ {F F' G G'} i, i < ar F → eqv F F' → eqv G G' → eqv (comp F G i) (comp F' G' i)
  unit_l : ∀ G, eqv (comp e G 0) G
  unit_r : ∀ F i, i < ar F → eqv (comp F e i) F
  seq : ∀ F G H i j, i < ar F → j < ar G → eqv (comp (comp F G i) H (i + j)) (comp F (comp G H j) i)
  par : ∀ F G H i c, i + (c + 1) < ar F →
    eqv (comp (comp F H (i + (c + 1))) G i) (comp (comp F G i) H (i + (ar G + c)))

/-- the endomorphism operad of X (x0 only fills the unused default of the unit) -/
def End (x0 : X) : Operad where
  Op := Op X
  ar F := F.n
  e := unit x0
  comp := comp
  eqv := Eqv
  refl := eqv_refl
  symm := eqv_symm
  trans := eqv_trans
  ar_e := rfl
  ar_comp _ _ _ _ := rfl
  resp i hi hF hG := comp_resp i hi hF hG
  unit_l := unit_left x0
  unit_r := unit_right x0
  seq := seq_assoc
  par := par_assoc

/-- an algebra of an operad on X: a law-preserving map into End X -/
structure Alg (O : Operad) (X : Type) (x0 : X) where
  act : O.Op → Op X
  ar : ∀ F, (act F).n = O.ar F
  resp : ∀ {F G}, O.eqv F G → Eqv (act F) (act G)
  unit : Eqv (act O.e) (Opd.unit x0)
  comp : ∀ F G i, i < O.ar F → Eqv (act (O.comp F G i)) (Opd.comp (act F) (act G) i)

/-- End X is an algebra over itself (on X) -/
def tautological (x0 : X) : Alg (End x0) X x0 where
  act F := F
  ar _ := rfl
  resp h := h
  unit := eqv_refl _
  comp _ _ _ _ := eqv_refl _

end Opd

end Found

#print axioms Found.Opd.split
#print axioms Found.Opd.unit_left
#print axioms Found.Opd.unit_right
#print axioms Found.Opd.seq_assoc
#print axioms Found.Opd.par_assoc
#print axioms Found.Opd.comp_resp
#print axioms Found.Opd.End
#print axioms Found.Opd.tautological
#print axioms Found.Opd.app_nil
#print axioms Found.Opd.app_assoc
#print axioms Found.Opd.tk_zero
#print axioms Found.Opd.dr_zero
#print axioms Found.Opd.tk_nil
#print axioms Found.Opd.dr_nil
#print axioms Found.Opd.tk_app
#print axioms Found.Opd.dr_app
#print axioms Found.Opd.tk_app0
#print axioms Found.Opd.dr_app0
#print axioms Found.Opd.tk_add
#print axioms Found.Opd.dr_add
#print axioms Found.Opd.len_tk
#print axioms Found.Opd.len_dr
#print axioms Found.Opd.tk_len
#print axioms Found.Opd.tk_tk
#print axioms Found.Opd.dr_tk
#print axioms Found.Opd.eqv_refl
#print axioms Found.Opd.eqv_symm
#print axioms Found.Opd.eqv_trans
#print axioms Found.Opd.pred_one_add
#print axioms Found.Opd.tk_app'
#print axioms Found.Opd.dr_app'
#print axioms Found.Opd.tk_app0'
#print axioms Found.Opd.dr_app0'
#print axioms Found.Opd.le_ex
#print axioms Found.Opd.len_app
#print axioms Found.Opd.len_tk_eq
