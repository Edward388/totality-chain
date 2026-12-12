/-
  ym/HaarGenP — T45C-g1 step 16 (polynomial model, part 1): for every Haar integral h of a gauge group G
  (stmt/clay/GaugeGrp.HaarOK) the product Haar integral of the box respects polynomial identity.
    hmono, hcons      h is linear on raw term lists (HaarOK.add, smul, congr)
    ev_partHG         evP ρ (partH h F) = h (specH ρ F)        (partial integral of the first matrix at a rational point)
    partH_peqG        PEq F F' → PEq (partH h F) (partH h F')
    block_succ        the block b+1 of a monomial is the block b of its shifted non-first part
    integN_succ       ∫_{n+1 links} F = ∫_{n links} shift (partH h F)       (Fubini: peel the first link)
    integN_peq        PEq F F' → ∫_{n links} F = ∫_{n links} F'    (so integG is well defined on polynomials)
  Lean 4 core only, no axioms.
-/
import stmt.clay.PartH
import stmt.clay.WilsonG
import stmt.clay.ExpCoef
import lib.NatSub

namespace HaarGenP

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH

/-! ## linearity of h -/

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem onlyX_single (c : Q) (m : List Nat) (hm : ∀ v, v ∈ m → isX G.N v = true) : OnlyX G.N [(c, m)] :=
  fun t ht v hv => by
    cases ht with
    | head => exact hm v hv
    | tail _ h' => nomatch h'

include hh in
theorem hmono (c : Q) (m : List Nat) (hm : ∀ v, v ∈ m → isX G.N v = true) :
    h [(c, m)] = mulQ c (h [(oneQ, m)]) := by
  rw [← hh.smul c [(oneQ, m)]]
  refine hh.congr _ _ (onlyX_single G c m hm) (onlyX_single G _ m hm) (fun ρ => ?_)
  show ratR.add (ratR.mul c (evMono ρ m)) ratR.zero = ratR.add (ratR.mul (ratR.mul c ratR.one) (evMono ρ ([] ++ m))) ratR.zero
  show ratR.add (ratR.mul c (evMono ρ m)) ratR.zero = ratR.add (ratR.mul (ratR.mul c ratR.one) (evMono ρ m)) ratR.zero
  lib_ring

include hh in
theorem hcons (t : Q × List Nat) (r : MP) : h (t :: r) = addQ (h [t]) (h r) := hh.add [t] r

include hh in
/-- **the partial integral of the first matrix at a rational point** -/
theorem ev_partHG (ρ : Nat → Q) : ∀ F : MP, evP ρ (partH G.N h F) = h (specH G.N ρ F)
  | [] => by
    show ratR.zero = h []
    rw [show h [] = mulQ zeroQ (h []) from hh.smul zeroQ []]
    show ratR.zero = ratR.mul ratR.zero (h [])
    lib_ring
  | (c, m) :: r => by
    show evP ρ (mpAdd (partMono G.N h c m) (partH G.N h r)) =
      h ((mulQ c (evMono ρ (fN G.N m)), fX G.N m) :: specH G.N ρ r)
    rw [evP_add, ev_partHG ρ r, hcons G h hh, hmono G h hh _ _ (fX_only G.N m)]
    show ratR.add (ratR.add (ratR.mul (ratR.mul c (h [(oneQ, fX G.N m)])) (evMono ρ (fN G.N m))) ratR.zero) _ =
      ratR.add (ratR.mul (ratR.mul c (evMono ρ (fN G.N m))) (h [(oneQ, fX G.N m)])) _
    lib_ring

include hh in
/-- **partH respects polynomial identity** -/
theorem partH_peqG (F F' : MP) (e : PEq F F') : PEq (partH G.N h F) (partH G.N h F') := fun ρ => by
  rw [ev_partHG G h hh, ev_partHG G h hh]
  exact hh.congr _ _ (specH_only _ ρ F) (specH_only _ ρ F') (fun σ => by rw [ev_specH, ev_specH]; exact e _)

end

/-! ## blocks of a monomial -/

theorem ble_add_r (a b : Nat) : ∀ c : Nat, Nat.ble (a + c) (b + c) = Nat.ble a b
  | 0 => rfl
  | c + 1 => ble_add_r a b c

theorem sub_add_add (u x : Nat) : ∀ B : Nat, (u + B) - (x + B) = u - x
  | 0 => rfl
  | B + 1 => (Nat.succ_sub_succ (u + B) (x + B)).trans (sub_add_add u x B)

/-- shift every variable down by B -/
def shiftM (B : Nat) (m : List Nat) : List Nat := m.map (fun v => v - B)

theorem filter_cons_t {p : Nat → Bool} {a : Nat} (l : List Nat) (h : p a = true) :
    List.filter p (a :: l) = a :: List.filter p l := by
  show (match p a with | true => a :: List.filter p l | false => List.filter p l) = a :: List.filter p l
  rw [h]

theorem filter_cons_f {p : Nat → Bool} {a : Nat} (l : List Nat) (h : p a = false) :
    List.filter p (a :: l) = List.filter p l := by
  show (match p a with | true => a :: List.filter p l | false => List.filter p l) = List.filter p l
  rw [h]

theorem le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem ble_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem succ_mul' (b B : Nat) : (b + 1) * B = b * B + B := Nat.succ_mul b B

/-- **the block b+1 of m is the block b of the shifted non-first part** -/
theorem block_succ (N b : Nat) : ∀ m : List Nat,
    blockPart (2 * N * N) (b + 1) m = blockPart (2 * N * N) b (shiftM (2 * N * N) (fN N m))
  | [] => rfl
  | v :: m => by
    have ih := block_succ N b m
    unfold blockPart at ih ⊢
    unfold fN at ih ⊢
    cases hx : isX N v with
    | true =>
      have hv : v + 1 ≤ 2 * N * N := le_of_ble hx
      have hf : (Nat.ble ((b + 1) * (2 * N * N)) v && Nat.blt v ((b + 1 + 1) * (2 * N * N))) = false := by
        cases e : Nat.ble ((b + 1) * (2 * N * N)) v with
        | false => rfl
        | true =>
          exfalso
          have h1 := le_of_ble e
          rw [succ_mul'] at h1
          exact Nat.lt_irrefl v (Nat.lt_of_lt_of_le hv (Nat.le_trans (Nat.le_add_left _ _) h1))
      rw [filter_cons_f (p := fun v => Nat.ble ((b + 1) * (2 * N * N)) v && Nat.blt v ((b + 1 + 1) * (2 * N * N))) (a := v) m hf, filter_cons_f (p := fun v => !isX N v) (a := v) m (show (!isX N v) = false by rw [hx]; rfl)]
      exact ih
    | false =>
      have hv : 2 * N * N ≤ v := by
        cases Nat.lt_or_ge v (2 * N * N) with
        | inl hl =>
          have h2 : isX N v = true := ble_of_le hl
          rw [hx] at h2; exact absurd h2 Bool.noConfusion
        | inr hr => exact hr
      obtain ⟨u, hu⟩ := LibNatSub.le_ex hv
      have hu' : v = u + 2 * N * N := hu.trans (Nat.add_comm _ _)
      rw [filter_cons_t (p := fun v => !isX N v) (a := v) m (show (!isX N v) = true by rw [hx]; rfl)]
      show List.map (fun v => v - (b + 1) * (2 * N * N))
          (List.filter (fun v => Nat.ble ((b + 1) * (2 * N * N)) v && Nat.blt v ((b + 1 + 1) * (2 * N * N))) (v :: m)) =
        List.map (fun v => v - b * (2 * N * N))
          (List.filter (fun v => Nat.ble (b * (2 * N * N)) v && Nat.blt v ((b + 1) * (2 * N * N)))
            ((v - 2 * N * N) :: shiftM (2 * N * N) (List.filter (fun v => !isX N v) m)))
      have hsub : v - 2 * N * N = u := by rw [hu']; exact LibNatSub.add_sub_r u _
      have p1 : Nat.ble ((b + 1) * (2 * N * N)) v = Nat.ble (b * (2 * N * N)) u := by
        rw [hu', succ_mul']; exact ble_add_r _ _ _
      have p2 : Nat.blt v ((b + 1 + 1) * (2 * N * N)) = Nat.blt u ((b + 1) * (2 * N * N)) := by
        show Nat.ble (v + 1) ((b + 1 + 1) * (2 * N * N)) = Nat.ble (u + 1) ((b + 1) * (2 * N * N))
        rw [hu', succ_mul' (b + 1), show u + 2 * N * N + 1 = u + 1 + 2 * N * N from by
          rw [Nat.add_assoc, Nat.add_comm (2 * N * N) 1, ← Nat.add_assoc]]
        exact ble_add_r _ _ _
      have p3 : v - (b + 1) * (2 * N * N) = u - b * (2 * N * N) := by
        rw [hu', succ_mul' b (2 * N * N)]; exact sub_add_add _ _ _
      rw [hsub]
      cases e : (Nat.ble (b * (2 * N * N)) u && Nat.blt u ((b + 1) * (2 * N * N))) with
      | true =>
        rw [filter_cons_t (p := fun v => Nat.ble ((b + 1) * (2 * N * N)) v && Nat.blt v ((b + 1 + 1) * (2 * N * N))) (a := v) m (show (Nat.ble ((b + 1) * (2 * N * N)) v && Nat.blt v ((b + 1 + 1) * (2 * N * N))) = true
          by rw [p1, p2]; exact e), filter_cons_t (p := fun v => Nat.ble (b * (2 * N * N)) v && Nat.blt v ((b + 1) * (2 * N * N))) (a := u) _ e]
        show (v - (b + 1) * (2 * N * N)) :: _ = (u - b * (2 * N * N)) :: _
        rw [p3]
        exact congrArg _ ih
      | false =>
        rw [filter_cons_f (p := fun v => Nat.ble ((b + 1) * (2 * N * N)) v && Nat.blt v ((b + 1 + 1) * (2 * N * N))) (a := v) m (show (Nat.ble ((b + 1) * (2 * N * N)) v && Nat.blt v ((b + 1 + 1) * (2 * N * N))) = false
          by rw [p1, p2]; exact e), filter_cons_f (p := fun v => Nat.ble (b * (2 * N * N)) v && Nat.blt v ((b + 1) * (2 * N * N))) (a := u) _ e]
        exact ih

theorem map_sub0 : ∀ m : List Nat, m.map (fun v => v - 0) = m
  | [] => rfl
  | v :: m => congrArg (List.cons v) (map_sub0 m)

/-- the block 0 of a monomial is its first-matrix part -/
theorem block_zero (N : Nat) (m : List Nat) : blockPart (2 * N * N) 0 m = fX N m := by
  show List.map (fun v => v - 0 * (2 * N * N)) (List.filter (fun v => Nat.ble (0 * (2 * N * N)) v && Nat.blt v ((0 + 1) * (2 * N * N))) m) =
    List.filter (isX N) m
  rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  exact map_sub0 _

/-! ## the product integral over n links -/

section
variable (G : GG) (h : MP → Q)

/-- the product over the links b < n of h on the block b of m (as integMonoG, with n links) -/
def integMonoN (n : Nat) (m : List Nat) : Q :=
  (List.range n).foldr (fun b acc => mulQ (h [(oneQ, blockPart (2 * G.N * G.N) b m)]) acc) oneQ

def integN (n : Nat) : MP → Q
  | [] => zeroQ
  | (c, m) :: r => addQ (mulQ c (integMonoN G h n m)) (integN n r)

theorem integG_eq (H : Nat) (F : MP) : integG G h H F = integN G h (nLinks H) F := by
  induction F with
  | nil => rfl
  | cons t r ih => cases t with | mk c m => show addQ _ (integG G h H r) = addQ _ (integN G h (nLinks H) r); rw [ih]; rfl

/-- products over b = k, …, k+n−1 -/
def prodB (f : Nat → Q) : Nat → Nat → Q
  | _, 0 => oneQ
  | k, n + 1 => mulQ (f k) (prodB f (k + 1) n)

theorem prodB_snoc (f : Nat → Q) : ∀ n k, prodB f k (n + 1) = mulQ (prodB f k n) (f (k + n))
  | 0, k => by show ratR.mul (f k) ratR.one = ratR.mul ratR.one (f (k + 0)); rw [Nat.add_zero]; lib_ring
  | n + 1, k => by
    show ratR.mul (f k) (prodB f (k + 1) (n + 1)) = ratR.mul (ratR.mul (f k) (prodB f (k + 1) n)) (f (k + (n + 1)))
    rw [prodB_snoc f n (k + 1), show k + 1 + n = k + (n + 1) from by rw [Nat.add_assoc, Nat.add_comm 1 n]]
    show ratR.mul (f k) (ratR.mul (prodB f (k + 1) n) (f (k + (n + 1)))) = _
    lib_ring

theorem prodB_congr (f g : Nat → Q) (e : ∀ b, f b = g b) : ∀ n k, prodB f k n = prodB g k n
  | 0, _ => rfl
  | n + 1, k => by
    show mulQ (f k) (prodB f (k + 1) n) = mulQ (g k) (prodB g (k + 1) n)
    rw [e k, prodB_congr f g e n (k + 1)]

theorem prodB_shift (f : Nat → Q) : ∀ n k, prodB f (k + 1) n = prodB (fun b => f (b + 1)) k n
  | 0, _ => rfl
  | n + 1, k => congrArg (mulQ (f (k + 1))) (prodB_shift f n (k + 1))

theorem foldr_mul (f : Nat → Q) (a : Q) : ∀ l : List Nat,
    l.foldr (fun b acc => mulQ (f b) acc) a = mulQ (l.foldr (fun b acc => mulQ (f b) acc) oneQ) a
  | [] => by show a = ratR.mul ratR.one a; lib_ring
  | b :: l => by
    show ratR.mul (f b) (l.foldr (fun b acc => mulQ (f b) acc) a) = ratR.mul (ratR.mul (f b) (l.foldr (fun b acc => mulQ (f b) acc) oneQ)) a
    rw [foldr_mul f a l]
    show ratR.mul (f b) (ratR.mul (l.foldr (fun b acc => mulQ (f b) acc) oneQ) a) = _
    lib_ring

theorem foldr_app (g : Nat → Q → Q) (a : Q) : ∀ l l' : List Nat, (l ++ l').foldr g a = l.foldr g (l'.foldr g a)
  | [], _ => rfl
  | b :: l, l' => congrArg (g b) (foldr_app g a l l')

theorem foldr_prodB (f : Nat → Q) : ∀ n, (List.range n).foldr (fun b acc => mulQ (f b) acc) oneQ = prodB f 0 n
  | 0 => rfl
  | n + 1 => by
    rw [ExpCoef.range_eq, show ExpCoef.rngL (n + 1) = ExpCoef.rngL n ++ [n] from rfl, foldr_app, foldr_mul,
      ← ExpCoef.range_eq, foldr_prodB f n, prodB_snoc, Nat.zero_add]
    show ratR.mul (prodB f 0 n) (ratR.mul (f n) ratR.one) = ratR.mul (prodB f 0 n) (f n)
    lib_ring

/-- **one link peeled off a monomial** -/
theorem integMonoN_succ (n : Nat) (m : List Nat) :
    integMonoN G h (n + 1) m = mulQ (h [(oneQ, fX G.N m)]) (integMonoN G h n (shiftM (2 * G.N * G.N) (fN G.N m))) := by
  unfold integMonoN
  rw [foldr_prodB, foldr_prodB]
  show mulQ (h [(oneQ, blockPart (2 * G.N * G.N) 0 m)]) (prodB _ (0 + 1) n) = _
  rw [block_zero, prodB_shift]
  exact congrArg _ (prodB_congr _ _ (fun b => by
    show h [(oneQ, blockPart (2 * G.N * G.N) (b + 1) m)] = h [(oneQ, blockPart (2 * G.N * G.N) b (shiftM (2 * G.N * G.N) (fN G.N m)))]
    rw [block_succ]) n 0)


/-- shift every variable of a polynomial down by B -/
def shiftP (B : Nat) (F : MP) : MP := F.map (fun t => (t.1, shiftM B t.2))

theorem ev_shiftM (ρ : Nat → Q) (B : Nat) : ∀ m : List Nat, evMono ρ (shiftM B m) = evMono (fun v => ρ (v - B)) m
  | [] => rfl
  | v :: m => congrArg (mulQ (ρ (v - B))) (ev_shiftM ρ B m)

theorem ev_shiftP (ρ : Nat → Q) (B : Nat) : ∀ F : MP, evP ρ (shiftP B F) = evP (fun v => ρ (v - B)) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ (shiftM B m))) (evP ρ (shiftP B r)) = addQ (mulQ c (evMono (fun v => ρ (v - B)) m)) _
    rw [ev_shiftM, ev_shiftP ρ B r]

/-- **Fubini: peel the first link** -/
theorem integN_succ (n : Nat) : ∀ F : MP,
    integN G h (n + 1) F = integN G h n (shiftP (2 * G.N * G.N) (partH G.N h F))
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (integMonoN G h (n + 1) m)) (integN G h (n + 1) r) =
      addQ (mulQ (mulQ c (h [(oneQ, fX G.N m)])) (integMonoN G h n (shiftM (2 * G.N * G.N) (fN G.N m))))
        (integN G h n (shiftP (2 * G.N * G.N) (partH G.N h r)))
    rw [integMonoN_succ, integN_succ n r]
    show ratR.add (ratR.mul c (ratR.mul (h [(oneQ, fX G.N m)]) (integMonoN G h n (shiftM (2 * G.N * G.N) (fN G.N m))))) _ =
      ratR.add (ratR.mul (ratR.mul c (h [(oneQ, fX G.N m)])) (integMonoN G h n (shiftM (2 * G.N * G.N) (fN G.N m)))) _
    lib_ring

theorem evMono_one : ∀ m : List Nat, evMono (fun _ => oneQ) m = oneQ
  | [] => rfl
  | v :: m => by
    show ratR.mul ratR.one (evMono (fun _ => oneQ) m) = ratR.one
    rw [evMono_one m]; show ratR.mul ratR.one ratR.one = ratR.one; lib_ring

theorem integN_zero : ∀ F : MP, integN G h 0 F = evP (fun _ => oneQ) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c oneQ) (integN G h 0 r) = addQ (mulQ c (evMono (fun _ => oneQ) m)) (evP (fun _ => oneQ) r)
    rw [evMono_one, integN_zero r]

/-- **the product Haar integral respects polynomial identity** -/
theorem integN_peq (hh : HaarOK G h) : ∀ (n : Nat) (F F' : MP), PEq F F' → integN G h n F = integN G h n F'
  | 0, F, F', e => by rw [integN_zero, integN_zero]; exact e _
  | n + 1, F, F', e => by
    rw [integN_succ, integN_succ]
    exact integN_peq hh n _ _ (fun ρ => by
      rw [ev_shiftP, ev_shiftP]; exact partH_peqG G h hh F F' e _)

theorem integG_peq (hh : HaarOK G h) (H : Nat) (F F' : MP) (e : PEq F F') : integG G h H F = integG G h H F' := by
  rw [integG_eq, integG_eq]; exact integN_peq G h hh _ F F' e

end

end HaarGenP

#print axioms HaarGenP.hmono
#print axioms HaarGenP.ev_partHG
#print axioms HaarGenP.partH_peqG
#print axioms HaarGenP.block_succ
#print axioms HaarGenP.block_zero
#print axioms HaarGenP.integMonoN_succ
#print axioms HaarGenP.integN_succ
#print axioms HaarGenP.integN_peq
#print axioms HaarGenP.integG_peq
