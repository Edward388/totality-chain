/-
  lib/acc/AccW67Cube.lean — T46 shared library, P vs NP cell 5' (round 1398). **Wall W67 reduced to a subcube
  statement.** Take a depth-2 circuit of r MOD_6 gates (gate g on x is gval (sw (a g) x n + c g), any weights) whose
  top reads the number of gates that are on, mod 6, and computes the second count bit on n inputs. If some assignment
  x0 of the inputs from m on makes the number of gates on constant mod 3 on the whole cube of the first m inputs, then
  hh (m - hh) <= 48 W_m for every hh <= m, where W_m counts the wires of weight not 0 mod 6 into the first m inputs
  (w67_cube). On such a cube the top reads only the parity of the number of gates on (crt6, par_on), so it is an XOR
  of the gates up to a constant (kap_split); the shifted target b2(|y| + C0) has the same F_4 functional as b2(|y|)
  (b2_add; constants and the parity are killed by Lf_indep), so main_gen of AccW65Proof applies.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2GatesL
import lib.acc.AccW65Proof
namespace LibAccW67Cube
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXorTop (xsF b2f)
open LibAccSubXor (cntB)
open LibAccM3Lf (Lf Lf_congr Lf_xor)
open LibAccW65Stmt (wiresM)
open LibAccSurvDP (Jb)
open LibAccSymLCirc (gval)
open LibAccB2Walsh (par par_add)

theorem six : 0 < 6 := Nat.succ_pos 5

/-- Gate g of the circuit on input x. -/
def gv (a : Nat → Nat → Nat) (c : Nat → Nat) (n g : Nat) (x : Nat → Bool) : Bool := gval (sw (a g) x n + c g)

/-- Number of gates g < r that are on. -/
def onC (F : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => onC F x r + cond (F r x) 1 0

/-- The cube on the first m inputs, the other inputs fixed by x0. -/
def emb (x0 : Nat → Bool) (m : Nat) (y : Nat → Bool) : Nat → Bool := fun i => cond (Nat.blt i m) (y i) (x0 i)

/-- The top as a function of the parity of the number of gates on, when that number is r0 mod 3. -/
def kap (psi : Nat → Bool) (r0 : Nat) (b : Bool) : Bool := psi (md 6 (3 * cond b 1 0 + 4 * r0))

theorem par_on (F : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) : ∀ r, md 2 (onC F x r) = cond (xsF F r x) 1 0
  | 0 => rfl
  | r + 1 => by
    show md 2 (onC F x r + cond (F r x) 1 0) = cond (xor (xsF F r x) (F r x)) 1 0
    rw [LibMod.md_add (show (0:Nat) < 2 by decide), par_on F x r]
    cases xsF F r x <;> cases F r x <;> rfl

theorem crt_s : ∀ s, s < 6 → s = md 6 (3 * md 2 s + 4 * md 3 s)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | k + 6, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))

theorem crt6 (t : Nat) : md 6 t = md 6 (3 * md 2 t + 4 * md 3 t) := by
  have hs := LibMod.spec 6 t
  have hl := LibMod.md_lt six t
  generalize LibMod.dv 6 t = q at hs
  generalize md 6 t = s at hs hl ⊢
  rw [hs]
  have e2 : md 2 (6 * q + s) = md 2 s := by
    rw [show 6 * q + s = s + 2 * (3 * q) by lib_nat]
    exact LibMod.md_add_mul (show (0:Nat) < 2 by decide) s (3 * q)
  have e3 : md 3 (6 * q + s) = md 3 s := by
    rw [show 6 * q + s = s + 3 * (2 * q) by lib_nat]
    exact LibMod.md_add_mul (show (0:Nat) < 3 by decide) s (2 * q)
  rw [e2, e3]
  exact crt_s s hl

theorem kap_split (k : Bool → Bool) (b : Bool) : k b = xor (k false) (xor (k true) (k false) && b) := by
  cases b
  · generalize k true = A
    generalize k false = B
    cases A <;> cases B <;> rfl
  · generalize k true = A
    generalize k false = B
    cases A <;> cases B <;> rfl

theorem xor_back (A B C : Bool) (h : A = xor B C) : C = xor B A := by
  rw [h]; cases B <;> cases C <;> rfl

theorem xsF_and (b : Bool) (F : Nat → (Nat → Bool) → Bool) (y : Nat → Bool) : ∀ r,
    xsF (fun g y => b && F g y) r y = (b && xsF F r y)
  | 0 => by cases b <;> rfl
  | r + 1 => by
    show xor (xsF (fun g y => b && F g y) r y) (b && F r y) = (b && xor (xsF F r y) (F r y))
    rw [xsF_and b F y r]
    cases b <;> cases xsF F r y <;> cases F r y <;> rfl

theorem xsF_comp (G : Nat → (Nat → Bool) → Bool) (e : (Nat → Bool) → (Nat → Bool)) (y : Nat → Bool) : ∀ r,
    xsF (fun g y' => G g (e y')) r y = xsF G r (e y)
  | 0 => rfl
  | r + 1 => by
    show xor (xsF (fun g y' => G g (e y')) r y) (G r (e y)) = xor (xsF G r (e y)) (G r (e y))
    rw [xsF_comp G e y r]

theorem emb_lo (x0 : Nat → Bool) (m : Nat) (y : Nat → Bool) (i : Nat) (h : i < m) : emb x0 m y i = y i := by
  show cond (Nat.blt i m) (y i) (x0 i) = y i
  rw [show Nat.blt i m = true from LibAccPairJ.p1_lo m i h]; rfl

theorem emb_hi (x0 : Nat → Bool) (m : Nat) (y : Nat → Bool) (i : Nat) (h : m ≤ i) : emb x0 m y i = x0 i := by
  show cond (Nat.blt i m) (y i) (x0 i) = x0 i
  rw [show Nat.blt i m = false from LibAccPairJ.p1_hi m i h]; rfl

theorem sw_emb_j (a : Nat → Nat) (x0 : Nat → Bool) (m : Nat) (y : Nat → Bool) : ∀ j,
    sw a (emb x0 m y) (m + j) = sw a y m + sw a (emb x0 m (fun _ => false)) (m + j)
  | 0 => by
    show sw a (emb x0 m y) m = sw a y m + sw a (emb x0 m (fun _ => false)) m
    rw [sw_congr a (emb x0 m y) y m (fun k hk => emb_lo x0 m y k hk),
      sw_congr a (emb x0 m (fun _ => false)) (fun _ => false) m (fun k hk => emb_lo x0 m _ k hk),
      LibAccB2Gates.sw_false a m]
    rfl
  | j + 1 => by
    show sw a (emb x0 m y) (m + j) + cond (emb x0 m y (m + j)) (a (m + j)) 0 =
      sw a y m + (sw a (emb x0 m (fun _ => false)) (m + j) + cond (emb x0 m (fun _ => false) (m + j)) (a (m + j)) 0)
    rw [sw_emb_j a x0 m y j, emb_hi x0 m y (m + j) (Nat.le_add_right m j),
      emb_hi x0 m (fun _ => false) (m + j) (Nat.le_add_right m j), Nat.add_assoc]

theorem sw_emb (a : Nat → Nat) (x0 : Nat → Bool) (m n : Nat) (y : Nat → Bool) (hm : m ≤ n) :
    sw a (emb x0 m y) n = sw a y m + sw a (emb x0 m (fun _ => false)) n := by
  obtain ⟨j, hj⟩ := Nat.le.dest hm
  rw [← hj]
  exact sw_emb_j a x0 m y j

theorem sw_md6 (a : Nat → Nat) (y : Nat → Bool) : ∀ m, md 6 (sw a y m) = md 6 (sw (fun i => md 6 (a i)) y m)
  | 0 => rfl
  | m + 1 => by
    show md 6 (sw a y m + cond (y m) (a m) 0) = md 6 (sw (fun i => md 6 (a i)) y m + cond (y m) (md 6 (a m)) 0)
    rw [LibMod.md_add six (sw a y m), LibMod.md_add six (sw (fun i => md 6 (a i)) y m), sw_md6 a y m]
    cases y m
    · rfl
    · show md 6 (md 6 (sw (fun i => md 6 (a i)) y m) + md 6 (a m)) =
        md 6 (md 6 (sw (fun i => md 6 (a i)) y m) + md 6 (md 6 (a m)))
      rw [LibMod.md_md six (a m)]

theorem gval_md (s K : Nat) : gval (s + K) = gval (md 6 s + K) := by
  have hs := LibMod.spec 6 s
  generalize LibMod.dv 6 s = q at hs
  generalize md 6 s = u at hs ⊢
  rw [hs, show 6 * q + u + K = (u + K) + 6 * q by lib_nat]
  exact LibAccB2GatesL.gval_mul (u + K) q

theorem gate_cube (a : Nat → Nat → Nat) (c : Nat → Nat) (x0 : Nat → Bool) (m n g : Nat) (hm : m ≤ n)
    (y : Nat → Bool) :
    gv a c n g (emb x0 m y) =
      gval (md 6 (sw (fun i => md 6 (a g i)) y m) + (sw (a g) (emb x0 m (fun _ => false)) n + c g)) := by
  show gval (sw (a g) (emb x0 m y) n + c g) = _
  rw [sw_emb (a g) x0 m n y hm, Nat.add_assoc, gval_md, sw_md6]

theorem cntB_emb (x0 : Nat → Bool) (m n : Nat) (hm : m ≤ n) (y : Nat → Bool) :
    cntB (emb x0 m y) n = cntB y m + cntB (emb x0 m (fun _ => false)) n := by
  rw [LibAccB2GatesL.cntF, LibAccB2GatesL.cntF, LibAccB2GatesL.cntF, sw_emb (fun _ => 1) x0 m n y hm]

theorem par4 (w : Nat) : par (w + 4) = par w := by
  show (!(!(!(!(par w))))) = par w
  cases par w <;> rfl

theorem b2_succ : ∀ w, b2f (w + 1) = xor (b2f w) (par w)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | w + 4 => by
    show b2f (w + 1) = xor (b2f w) (par (w + 4))
    rw [par4, b2_succ w]

theorem b2_add (u : Nat) : ∀ v, b2f (u + v) = xor (xor (b2f u) (b2f v)) (par u && par v)
  | 0 => by
    show b2f u = xor (xor (b2f u) false) (par u && false)
    cases b2f u <;> cases par u <;> rfl
  | v + 1 => by
    show b2f (u + v + 1) = xor (xor (b2f u) (b2f (v + 1))) (par u && par (v + 1))
    rw [b2_succ (u + v), b2_succ v, b2_add u v, par_add u v]
    show xor (xor (xor (b2f u) (b2f v)) (par u && par v)) (xor (par u) (par v)) =
      xor (xor (b2f u) (xor (b2f v) (par v))) (par u && !(par v))
    cases b2f u <;> cases b2f v <;> cases par u <;> cases par v <;> rfl

theorem par_cnt (y : Nat → Bool) : ∀ m, par (cntB y m) = xsF (fun i y' => y' i) m y
  | 0 => rfl
  | m + 1 => by
    show par (cntB y m + cond (y m) 1 0) = xor (xsF (fun i y' => y' i) m y) (y m)
    rw [par_add, par_cnt y m]
    cases y m <;> cases xsF (fun i y' => y' i) m y <;> rfl

theorem sumF_z (v : Nat → LibAccF4.F4) : ∀ t, (∀ g, g < t → v g = .z) → LibAccM2M3And.sumF v t = .z
  | 0, _ => rfl
  | t + 1, h => by
    show LibAccF4.add (LibAccM2M3And.sumF v t) (v t) = .z
    rw [sumF_z v t (fun g hg => h g (Nat.lt_succ_of_lt hg)), h t (Nat.lt_succ_self t)]
    rfl

theorem Lf_const (J : Nat → Nat) (m p : Nat) (hJ : J p = 0) (hp : p < m) (b : Bool) : Lf J m (fun _ => b) = .z :=
  LibAccW65Proof.Lf_indep J p hJ m hp (fun _ => b) (fun _ _ _ => rfl)

theorem Lf_coord (J : Nat → Nat) (m x y : Nat) (hx : J x = 0) (hy : J y = 0) (hxm : x < m) (hym : y < m)
    (hxy : x ≠ y) (i : Nat) : Lf J m (fun z => z i) = .z := by
  cases hb : Nat.beq i x
  · exact LibAccW65Proof.Lf_indep J x hx m hxm (fun z => z i)
      (fun z z' hz => hz i (fun h => by rw [h, LibMod.beq_self] at hb; exact Bool.noConfusion hb))
  · have e : i = x := Nat.eq_of_beq_eq_true hb
    exact LibAccW65Proof.Lf_indep J y hy m hym (fun z => z i)
      (fun z z' hz => hz i (fun h => hxy (e.symm.trans h)))

theorem Lf_par (J : Nat → Nat) (m x y : Nat) (hx : J x = 0) (hy : J y = 0) (hxm : x < m) (hym : y < m)
    (hxy : x ≠ y) (pc : Bool) : Lf J m (fun z => par (cntB z m) && pc) = .z := by
  cases pc
  · exact (Lf_congr J m _ (fun _ => false) (fun z => by cases par (cntB z m) <;> rfl)).trans
      (LibAccM3Lf.Lf_false J m)
  · refine (Lf_congr J m _ (xsF (fun i y' => y' i) m) (fun z => ?_)).trans ?_
    · show (par (cntB z m) && true) = xsF (fun i y' => y' i) m z
      rw [par_cnt z m]; cases xsF (fun i y' => y' i) m z <;> rfl
    · rw [LibAccM2M3And.Lf_xs J m (fun i y' => y' i) m]
      exact sumF_z _ m (fun i _ => Lf_coord J m x y hx hy hxm hym hxy i)

/-- The gate maps of the XOR circuit on the cube. -/
def hG (a : Nat → Nat → Nat) (c : Nat → Nat) (x0 : Nat → Bool) (m n : Nat) (K : Bool) (g t : Nat) : Bool :=
  K && gval (t + (sw (a g) (emb x0 m (fun _ => false)) n + c g))

/-- **w67_cube**: a cube on which the number of gates on is constant mod 3 forces quadratic wires. -/
theorem w67_cube (n m r r0 : Nat) (a : Nat → Nat → Nat) (c : Nat → Nat) (psi : Nat → Bool) (x0 : Nat → Bool)
    (hm : m ≤ n) (hC : ∀ x : Nat → Bool, psi (md 6 (onC (gv a c n) x r)) = b2f (cntB x n))
    (hR : ∀ y : Nat → Bool, md 3 (onC (gv a c n) (emb x0 m y) r) = r0) (hh : Nat) (hhm : hh ≤ m) :
    hh * (m - hh) ≤ 48 * wiresM (fun g i => md 6 (a g i)) r m := by
  have hA : ∀ y : Nat → Bool, kap psi r0 (xsF (gv a c n) r (emb x0 m y)) = b2f (cntB (emb x0 m y) n) := by
    intro y
    have h1 := hC (emb x0 m y)
    rw [crt6 (onC (gv a c n) (emb x0 m y) r), par_on, hR y] at h1
    exact h1
  have pt : ∀ z : Nat → Bool,
      xsF (fun g y => hG a c x0 m n (xor (kap psi r0 true) (kap psi r0 false)) g
        (md 6 (sw (fun i => md 6 (a g i)) y m))) r z =
      xor (kap psi r0 false) (xor (xor (b2f (cntB z m)) (b2f (cntB (emb x0 m (fun _ => false)) n)))
        (par (cntB z m) && par (cntB (emb x0 m (fun _ => false)) n))) := by
    intro z
    have e1 := xsF_and (xor (kap psi r0 true) (kap psi r0 false))
      (fun g y => gval (md 6 (sw (fun i => md 6 (a g i)) y m) + (sw (a g) (emb x0 m (fun _ => false)) n + c g))) z r
    have e2 := LibAccB2Gates.xsF_lt
      (fun g y => gval (md 6 (sw (fun i => md 6 (a g i)) y m) + (sw (a g) (emb x0 m (fun _ => false)) n + c g)))
      (fun g y' => gv a c n g (emb x0 m y')) z z r (fun g _ => (gate_cube a c x0 m n g hm z).symm)
    have e3 := xsF_comp (gv a c n) (emb x0 m) z r
    have k2 := xor_back _ _ _ (kap_split (kap psi r0) (xsF (gv a c n) r (emb x0 m z)))
    refine e1.trans ?_
    rw [e2, e3, k2, hA z, cntB_emb x0 m n hm z, b2_add]
  refine LibAccW65Proof.main_gen
    (fun y => xsF (fun g y => hG a c x0 m n (xor (kap psi r0 true) (kap psi r0 false)) g
        (md 6 (sw (fun i => md 6 (a g i)) y m))) r y)
    (hG a c x0 m n (xor (kap psi r0 true) (kap psi r0 false))) (fun g i => md 6 (a g i)) r m hh
    (fun g i => LibMod.md_lt six (a g i)) hhm (fun _ => rfl) ?_
  intro x yy β hx hy hyn
  have hxy : x < yy := Nat.lt_of_lt_of_le hx hy
  have hxm : x < m := Nat.lt_trans hxy hyn
  have hne : x ≠ yy := Nat.ne_of_lt hxy
  have jx := LibAccW65Proof.jb_x x yy β
  have jy := LibAccW65Proof.jb_y x yy β
  rw [Lf_congr _ m _ _ pt, Lf_xor, Lf_xor, Lf_xor, Lf_const _ m x jx hxm, Lf_const _ m x jx hxm,
    Lf_par _ m x yy jx jy hxm hyn hne, LibAccF4.add_z, LibAccF4.add_z, LibAccF4.add_comm, LibAccF4.add_z]
  exact LibAccW65Proof.b2_nz m hh x yy β hx hy hyn

/-- **CubeB2 (open statement, not a proof):** every circuit of the w67_cube model that computes the second count bit
  has, after fixing the inputs from m on, a cube on the first m inputs where the number of gates on is constant mod 3,
  with n^e <= C (m m + W + 1)^f for fixed f < e, W the wires of weight not 0 mod 6. The wire term is needed: a pure XOR
  of pair gates has only small such cubes but about n^2 wires. With w67_cube this gives a polynomial gap for the
  wires (wall W67). -/
def CubeB2 : Prop := ∃ C e f : Nat, f < e ∧ ∀ (n r : Nat) (a : Nat → Nat → Nat) (c : Nat → Nat) (psi : Nat → Bool),
  (∀ x : Nat → Bool, psi (md 6 (onC (gv a c n) x r)) = b2f (cntB x n)) →
  ∃ m r0 : Nat, ∃ x0 : Nat → Bool, m ≤ n ∧ (∀ y : Nat → Bool, md 3 (onC (gv a c n) (emb x0 m y) r) = r0) ∧
    n ^ e ≤ C * (m * m + wiresM (fun g i => md 6 (a g i)) r n + 1) ^ f

end LibAccW67Cube

#print axioms LibAccW67Cube.six
#print axioms LibAccW67Cube.gv
#print axioms LibAccW67Cube.onC
#print axioms LibAccW67Cube.emb
#print axioms LibAccW67Cube.kap
#print axioms LibAccW67Cube.par_on
#print axioms LibAccW67Cube.crt_s
#print axioms LibAccW67Cube.crt6
#print axioms LibAccW67Cube.kap_split
#print axioms LibAccW67Cube.xor_back
#print axioms LibAccW67Cube.xsF_and
#print axioms LibAccW67Cube.xsF_comp
#print axioms LibAccW67Cube.emb_lo
#print axioms LibAccW67Cube.emb_hi
#print axioms LibAccW67Cube.sw_emb_j
#print axioms LibAccW67Cube.sw_emb
#print axioms LibAccW67Cube.sw_md6
#print axioms LibAccW67Cube.gval_md
#print axioms LibAccW67Cube.gate_cube
#print axioms LibAccW67Cube.cntB_emb
#print axioms LibAccW67Cube.par4
#print axioms LibAccW67Cube.b2_succ
#print axioms LibAccW67Cube.b2_add
#print axioms LibAccW67Cube.par_cnt
#print axioms LibAccW67Cube.sumF_z
#print axioms LibAccW67Cube.Lf_const
#print axioms LibAccW67Cube.Lf_coord
#print axioms LibAccW67Cube.Lf_par
#print axioms LibAccW67Cube.hG
#print axioms LibAccW67Cube.w67_cube
#print axioms LibAccW67Cube.CubeB2
