/-
  lib/acc/AccD2Fin.lean — T46 shared library, P vs NP cell 5' (round 919a, toward W65deg). **Finite core of the
  degree-2 fan-in bound.** For an output table m of a MOD_6 gate (value hb m (md 6 s)), d3 m a b c s is the third
  difference at sum s along weights a, b, c, and q m a b the second difference at 0 (the pair coefficient). smask d e f
  is the bit mask of the subset sums mod 6 of three weights. d2_six: for weights a, b, c, d, e, f in {1, 2, 4, 5}
  with c even or one of d, e, f odd, if d3 vanishes at every subset sum of d, e, f then q m a b = 0. Proof: smask
  takes one of 11 values (smask_find), and lemS checks the 64 x 11 x 64 cases by decide. The excluded case (c odd,
  d, e, f all even) really fails (work/certs/b2m3/lemA.py). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlockRule
namespace LibAccD2Fin
set_option autoImplicit false
open LibMod (md)
open LibAccLucasCoef (hb)
open LibAccBlockRule (wt anyN any_false or_false_l or_false_r)

def G (m s : Nat) : Bool := hb m (md 6 s)

def d3 (m a b c s : Nat) : Bool :=
  xor (xor (xor (G m s) (G m (s + a))) (xor (G m (s + b)) (G m (s + c))))
    (xor (xor (G m (s + a + b)) (G m (s + a + c))) (xor (G m (s + b + c)) (G m (s + a + b + c))))

def q (m a b : Nat) : Bool := xor (xor (G m 0) (G m a)) (xor (G m b) (G m (a + b)))

/-- r is a subset sum of d, e, f mod 6. -/
def memb (d e f r : Nat) : Bool :=
  Nat.beq (md 6 0) r || Nat.beq (md 6 d) r || Nat.beq (md 6 e) r || Nat.beq (md 6 f) r ||
  Nat.beq (md 6 (d + e)) r || Nat.beq (md 6 (d + f)) r || Nat.beq (md 6 (e + f)) r || Nat.beq (md 6 (d + e + f)) r

/-- Bit mask of the subset sums (bit r is hb (smask d e f) r). -/
def smask (d e f : Nat) : Nat :=
  cond (memb d e f 0) 1 0 + cond (memb d e f 1) 2 0 + cond (memb d e f 2) 4 0 + cond (memb d e f 3) 8 0 +
  cond (memb d e f 4) 16 0 + cond (memb d e f 5) 32 0

/-- The 11 masks that occur. -/
def L11 : Nat → Nat
  | 0 => 15 | 1 => 31 | 2 => 63 | 3 => 47 | 4 => 55 | 5 => 39 | 6 => 59 | 7 => 51 | 8 => 61 | 9 => 21 | _ => 57

def find11 (S : Nat) : Nat :=
  if S = 15 then 0 else if S = 31 then 1 else if S = 63 then 2 else if S = 47 then 3 else if S = 55 then 4
  else if S = 39 then 5 else if S = 59 then 6 else if S = 51 then 7 else if S = 61 then 8 else if S = 21 then 9
  else 10

def ev (w : Nat) : Bool := Nat.beq (w % 2) 0

/-- d3 vanishes at every residue of the mask S (checked on s < 6). -/
def hypS (m a b c S : Nat) : Nat → Bool
  | 0 => true
  | s + 1 => (!hb S s || !d3 m a b c s) && hypS m a b c S s

def badS (m a b c t : Nat) : Bool :=
  (ev c || !Nat.beq (L11 t) 21) && hypS m a b c (L11 t) 6 && q m a b

def allS : Bool :=
  anyN (fun ka => anyN (fun kb => anyN (fun kc => anyN (fun t => anyN (fun m =>
    badS m (wt ka) (wt kb) (wt kc) t) 64) 11) 4) 4) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allS_false : allS = false := by decide

def badM (kd ke kf : Nat) : Bool :=
  !(Nat.beq (L11 (find11 (smask (wt kd) (wt ke) (wt kf)))) (smask (wt kd) (wt ke) (wt kf))) ||
  !Nat.blt (find11 (smask (wt kd) (wt ke) (wt kf))) 11 ||
  ((!ev (wt kd) || !ev (wt ke) || !ev (wt kf)) && Nat.beq (smask (wt kd) (wt ke) (wt kf)) 21)

def allM : Bool := anyN (fun kd => anyN (fun ke => anyN (fun kf => badM kd ke kf) 4) 4) 4

set_option maxRecDepth 100000 in
theorem allM_false : allM = false := by decide

theorem memb_smask (d e f : Nat) : ∀ r, r < 6 → hb (smask d e f) r = memb d e f r
  | 0, _ => by
    unfold smask; generalize memb d e f 0 = b0; generalize memb d e f 1 = b1; generalize memb d e f 2 = b2
    generalize memb d e f 3 = b3; generalize memb d e f 4 = b4; generalize memb d e f 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | 1, _ => by
    unfold smask; generalize memb d e f 0 = b0; generalize memb d e f 1 = b1; generalize memb d e f 2 = b2
    generalize memb d e f 3 = b3; generalize memb d e f 4 = b4; generalize memb d e f 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | 2, _ => by
    unfold smask; generalize memb d e f 0 = b0; generalize memb d e f 1 = b1; generalize memb d e f 2 = b2
    generalize memb d e f 3 = b3; generalize memb d e f 4 = b4; generalize memb d e f 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | 3, _ => by
    unfold smask; generalize memb d e f 0 = b0; generalize memb d e f 1 = b1; generalize memb d e f 2 = b2
    generalize memb d e f 3 = b3; generalize memb d e f 4 = b4; generalize memb d e f 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | 4, _ => by
    unfold smask; generalize memb d e f 0 = b0; generalize memb d e f 1 = b1; generalize memb d e f 2 = b2
    generalize memb d e f 3 = b3; generalize memb d e f 4 = b4; generalize memb d e f 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | 5, _ => by
    unfold smask; generalize memb d e f 0 = b0; generalize memb d e f 1 = b1; generalize memb d e f 2 = b2
    generalize memb d e f 3 = b3; generalize memb d e f 4 = b4; generalize memb d e f 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  | k + 6, hk => absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 6 k))

theorem hypS_of (m a b c S : Nat) : ∀ n, (∀ r, r < n → hb S r = true → d3 m a b c r = false) → hypS m a b c S n = true
  | 0, _ => rfl
  | n + 1, H => by
    show ((!hb S n || !d3 m a b c n) && hypS m a b c S n) = true
    rw [hypS_of m a b c S n (fun r hr => H r (Nat.lt_succ_of_lt hr))]
    match e : hb S n with
    | false => rfl
    | true => rw [H n (Nat.lt_succ_self n) e]; rfl

theorem beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-- **d2_six.** -/
theorem d2_six (ka kb kc kd ke kf m : Nat) (ha : ka < 4) (hb' : kb < 4) (hc : kc < 4) (hd : kd < 4) (he : ke < 4)
    (hf : kf < 4) (hm : m < 64)
    (hev : ev (wt kc) = true ∨ ev (wt kd) = false ∨ ev (wt ke) = false ∨ ev (wt kf) = false)
    (H : ∀ r, r < 6 → memb (wt kd) (wt ke) (wt kf) r = true → d3 m (wt ka) (wt kb) (wt kc) r = false) :
    q m (wt ka) (wt kb) = false := by
  have bm := any_false _ 4 (any_false _ 4 (any_false _ 4 allM_false kd hd) ke he) kf hf
  unfold badM at bm
  have b12 := or_false_l bm
  have b3 := or_false_r bm
  have b1 := or_false_l b12
  have b2 := or_false_r b12
  let S := smask (wt kd) (wt ke) (wt kf)
  let t := find11 S
  have eS : L11 t = S := by
    have := b1; revert this
    show (!(Nat.beq (L11 t) S)) = false → L11 t = S
    intro h; cases e : Nat.beq (L11 t) S
    · rw [e] at h; exact absurd h (fun x => Bool.noConfusion x)
    · exact beq_eq e
  have ht : t < 11 := by
    have := b2; revert this
    show (!Nat.blt t 11) = false → t < 11
    intro h; cases e : Nat.blt t 11
    · rw [e] at h; exact absurd h (fun x => Bool.noConfusion x)
    · exact Nat.le_of_ble_eq_true e
  have hyp : hypS m (wt ka) (wt kb) (wt kc) (L11 t) 6 = true := by
    rw [eS]
    exact hypS_of m _ _ _ S 6 (fun r hr hbr => H r hr ((memb_smask _ _ _ r hr).symm.trans hbr))
  have cnd : (ev (wt kc) || !Nat.beq (L11 t) 21) = true := by
    rw [eS]
    match hev with
    | Or.inl e => rw [e]; rfl
    | Or.inr odd =>
      have nz : Nat.beq S 21 = false := by
        have h3 : ((!ev (wt kd) || !ev (wt ke) || !ev (wt kf)) && Nat.beq S 21) = false := b3
        have o : (!ev (wt kd) || !ev (wt ke) || !ev (wt kf)) = true := by
          match odd with
          | Or.inl e => rw [e]; rfl
          | Or.inr (Or.inl e) => rw [e]; cases ev (wt kd) <;> rfl
          | Or.inr (Or.inr e) => rw [e]; cases ev (wt kd) <;> cases ev (wt ke) <;> rfl
        rw [o] at h3; exact h3
      rw [nz]; cases ev (wt kc) <;> rfl
  have bs := any_false _ 64 (any_false _ 11 (any_false _ 4 (any_false _ 4 (any_false _ 4 allS_false ka ha) kb hb')
    kc hc) t ht) m hm
  unfold badS at bs
  rw [cnd, hyp] at bs
  exact bs

end LibAccD2Fin

#print axioms LibAccD2Fin.G
#print axioms LibAccD2Fin.d3
#print axioms LibAccD2Fin.q
#print axioms LibAccD2Fin.memb
#print axioms LibAccD2Fin.smask
#print axioms LibAccD2Fin.L11
#print axioms LibAccD2Fin.find11
#print axioms LibAccD2Fin.ev
#print axioms LibAccD2Fin.hypS
#print axioms LibAccD2Fin.badS
#print axioms LibAccD2Fin.allS
#print axioms LibAccD2Fin.allS_false
#print axioms LibAccD2Fin.badM
#print axioms LibAccD2Fin.allM
#print axioms LibAccD2Fin.allM_false
#print axioms LibAccD2Fin.memb_smask
#print axioms LibAccD2Fin.hypS_of
#print axioms LibAccD2Fin.beq_eq
#print axioms LibAccD2Fin.d2_six
