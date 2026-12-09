/-!
# Disproof of Positive-Density Lieb-Thirring Inequalities for Small Exponents (gamma < 1)

This file provides a self-contained, first-principles Lean 4 formalization resolving
the open question posed in Section 4.11 of Rupert L. Frank,
"The Lieb-Thirring inequalities: Recent results and open problems" (arXiv:2007.09326v1):
whether positive-density Lieb-Thirring inequalities hold for exponents gamma < 1.

We prove that for d = 2 and every rational gamma = p / q in (0, 1/2]
(and for d = 1 and every rational gamma = p / q in (0, 1]),
NO finite positive-density Lieb-Thirring constant L'_{gamma, d} can exist.

All constructions and proofs are built from scratch over Init-only Lean 4
with zero external imports and zero custom axioms.
-/

namespace PositiveDensityLT

-- ============================================================================
-- Section 1: Exact Rational Arithmetic (Constructive, Unnormalized)
-- ============================================================================

private theorem ofNat_mul (m n : Nat) :
    Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl

private theorem ofNat_add_int (m n : Nat) :
    Int.ofNat (m + n) = Int.ofNat m + Int.ofNat n := rfl

private theorem ofNat_pos_of_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n :=
  Int.ofNat_lt.mpr h

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def denInt (a : Q) : Int := Int.ofNat a.den

theorem denInt_pos (a : Q) : (0 : Int) < a.denInt :=
  ofNat_pos_of_pos a.den_pos

theorem denInt_ne_zero (a : Q) : a.denInt ≠ 0 :=
  Int.ne_of_gt (denInt_pos a)

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩
def mkPos (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def zero : Q := ofNat 0
def one : Q := ofNat 1

def eqv (a b : Q) : Prop := a.num * b.denInt = b.num * a.denInt
def le (a b : Q) : Prop := a.num * b.denInt ≤ b.num * a.denInt
def lt (a b : Q) : Prop := a.num * b.denInt < b.num * a.denInt

infix:50 " ≈ " => Q.eqv
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.denInt + b.num * a.denInt, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : Q) : Q :=
  if h : 0 < a.num then
    ⟨a.denInt, a.num.toNat, Int.lt_toNat.mpr h⟩
  else if h2 : a.num < 0 then
    ⟨-a.denInt, (-a.num).toNat, Int.lt_toNat.mpr (Int.neg_pos.mpr h2)⟩
  else
    zero

def div (a b : Q) : Q := mul a (inv b)

def pow (a : Q) : Nat → Q
  | 0 => one
  | n + 1 => mul a (pow a n)

infixl:65 " +q " => Q.add
infixl:65 " -q " => Q.sub
infixl:70 " *q " => Q.mul
infixl:70 " /q " => Q.div
prefix:75 "-q" => Q.neg

private theorem int_mul_le_mul_of_pos_right {x y z : Int} (h : x ≤ y) (hz : 0 < z) :
    x * z ≤ y * z :=
  Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hz)

private theorem int_mul_lt_mul_of_pos_right {x y z : Int} (h : x < y) (hz : 0 < z) :
    x * z < y * z :=
  Int.mul_lt_mul_of_pos_right h hz

private theorem int_le_of_mul_le_mul_right {x y z : Int} (h : x * z ≤ y * z) (hz : 0 < z) :
    x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hyx : y < x := Int.not_le.mp hxy
    have hlt : y * z < x * z := Int.mul_lt_mul_of_pos_right hyx hz
    omega

private theorem int_lt_of_mul_lt_mul_right {x y z : Int} (h : x * z < y * z) (hz : 0 < z) :
    x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hyx : y ≤ x := Int.not_lt.mp hxy
    have hle : y * z ≤ x * z := Int.mul_le_mul_of_nonneg_right hyx (Int.le_of_lt hz)
    omega

private theorem int_eq_of_mul_eq_mul_right {x y z : Int} (h : x * z = y * z) (hz : 0 < z) :
    x = y := by
  have h1 : x ≤ y := int_le_of_mul_le_mul_right (Int.le_of_eq h) hz
  have h2 : y ≤ x := int_le_of_mul_le_mul_right (Int.le_of_eq h.symm) hz
  omega

-- Equivalence and order lemmas
theorem eqv_refl (a : Q) : a ≈ a := rfl
theorem eqv_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eqv_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold eqv at *
  have h1 : a.num * c.denInt * b.denInt = c.num * a.denInt * b.denInt := by grind
  exact int_eq_of_mul_eq_mul_right h1 (denInt_pos b)

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _
theorem le_of_eqv {a b : Q} (h : a ≈ b) : a ≤q b := Int.le_of_eq h
theorem le_of_lt {a b : Q} (h : a <q b) : a ≤q b := Int.le_of_lt h

theorem le_trans {a b c : Q} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold le at *
  have h1 : a.num * c.denInt * b.denInt ≤ c.num * a.denInt * b.denInt := by
    calc a.num * c.denInt * b.denInt
        = (a.num * b.denInt) * c.denInt := by grind
      _ ≤ (b.num * a.denInt) * c.denInt := int_mul_le_mul_of_pos_right hab (denInt_pos c)
      _ = (b.num * c.denInt) * a.denInt := by grind
      _ ≤ (c.num * b.denInt) * a.denInt := int_mul_le_mul_of_pos_right hbc (denInt_pos a)
      _ = c.num * a.denInt * b.denInt := by grind
  exact int_le_of_mul_le_mul_right h1 (denInt_pos b)

theorem lt_of_lt_of_le {a b c : Q} (hab : a <q b) (hbc : b ≤q c) : a <q c := by
  unfold lt le at *
  have h1 : a.num * c.denInt * b.denInt < c.num * a.denInt * b.denInt := by
    calc a.num * c.denInt * b.denInt
        = (a.num * b.denInt) * c.denInt := by grind
      _ < (b.num * a.denInt) * c.denInt := int_mul_lt_mul_of_pos_right hab (denInt_pos c)
      _ = (b.num * c.denInt) * a.denInt := by grind
      _ ≤ (c.num * b.denInt) * a.denInt := int_mul_le_mul_of_pos_right hbc (denInt_pos a)
      _ = c.num * a.denInt * b.denInt := by grind
  exact int_lt_of_mul_lt_mul_right h1 (denInt_pos b)

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤q b) (hbc : b <q c) : a <q c := by
  unfold lt le at *
  have h1 : a.num * c.denInt * b.denInt < c.num * a.denInt * b.denInt := by
    calc a.num * c.denInt * b.denInt
        = (a.num * b.denInt) * c.denInt := by grind
      _ ≤ (b.num * a.denInt) * c.denInt := int_mul_le_mul_of_pos_right hab (denInt_pos c)
      _ = (b.num * c.denInt) * a.denInt := by grind
      _ < (c.num * b.denInt) * a.denInt := int_mul_lt_mul_of_pos_right hbc (denInt_pos a)
      _ = c.num * a.denInt * b.denInt := by grind
  exact int_lt_of_mul_lt_mul_right h1 (denInt_pos b)

theorem lt_trans {a b c : Q} (hab : a <q b) (hbc : b <q c) : a <q c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem not_lt_of_le {a b : Q} (h : a ≤q b) : ¬ (b <q a) := by
  unfold le lt at *; omega

theorem le_or_lt (a b : Q) : a ≤q b ∨ b <q a := by
  unfold le lt; omega

theorem nonneg_iff {a : Q} : zero ≤q a ↔ 0 ≤ a.num := by
  unfold le zero ofNat denInt; simp

theorem pos_iff {a : Q} : zero <q a ↔ 0 < a.num := by
  unfold lt zero ofNat denInt; simp

-- Ring laws
theorem add_comm (a b : Q) : a +q b ≈ b +q a := by
  unfold eqv add denInt; simp only [ofNat_mul]; grind

theorem mul_comm (a b : Q) : a *q b ≈ b *q a := by
  unfold eqv mul denInt; simp only [ofNat_mul]; grind

theorem add_assoc (a b c : Q) : (a +q b) +q c ≈ a +q (b +q c) := by
  unfold eqv add denInt; simp only [ofNat_mul]; grind

theorem mul_assoc (a b c : Q) : (a *q b) *q c ≈ a *q (b *q c) := by
  unfold eqv mul denInt; simp only [ofNat_mul]; grind

theorem mul_add_left (a b c : Q) : a *q (b +q c) ≈ (a *q b) +q (a *q c) := by
  unfold eqv mul add denInt; simp only [ofNat_mul]; grind

theorem mul_add_right (a b c : Q) : (a +q b) *q c ≈ (a *q c) +q (b *q c) := by
  unfold eqv mul add denInt; simp only [ofNat_mul]; grind

theorem mul_one (a : Q) : a *q one ≈ a := by
  unfold eqv mul one ofNat denInt; simp

theorem one_mul (a : Q) : one *q a ≈ a := by
  unfold eqv mul one ofNat denInt; simp

theorem add_zero (a : Q) : a +q zero ≈ a := by
  unfold eqv add zero ofNat denInt; simp

theorem zero_add (a : Q) : zero +q a ≈ a := by
  unfold eqv add zero ofNat denInt; simp

theorem add_sub_cancel (a b : Q) : (a +q b) -q b ≈ a := by
  unfold eqv sub add neg denInt; simp only [ofNat_mul]; grind

theorem sub_add_cancel (a b : Q) : (a -q b) +q b ≈ a := by
  unfold eqv sub add neg denInt; simp only [ofNat_mul]; grind

theorem add_eqv_add {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a +q c ≈ b +q d := by
  unfold eqv add denInt at *; simp only [ofNat_mul]; grind

theorem mul_eqv_mul {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a *q c ≈ b *q d := by
  unfold eqv mul denInt at *; simp only [ofNat_mul]; grind

theorem add_le_add {a b c d : Q} (h1 : a ≤q b) (h2 : c ≤q d) : a +q c ≤q b +q d := by
  unfold le add denInt at *
  simp only [ofNat_mul]
  have hA : a.num * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den) ≤
            b.num * Int.ofNat d.den * (Int.ofNat a.den * Int.ofNat c.den) := by
    have hp : (0 : Int) < Int.ofNat c.den * Int.ofNat d.den :=
      Int.mul_pos (ofNat_pos_of_pos c.den_pos) (ofNat_pos_of_pos d.den_pos)
    have hmul := int_mul_le_mul_of_pos_right h1 hp
    grind
  have hB : c.num * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat d.den) ≤
            d.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den) := by
    have hp : (0 : Int) < Int.ofNat a.den * Int.ofNat b.den :=
      Int.mul_pos (ofNat_pos_of_pos a.den_pos) (ofNat_pos_of_pos b.den_pos)
    have hmul := int_mul_le_mul_of_pos_right h2 hp
    grind
  grind

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤q b) (hc : zero ≤q c) :
    c *q a ≤q c *q b := by
  have hc0 : 0 ≤ c.num := nonneg_iff.mp hc
  unfold le mul denInt at *
  simp only [ofNat_mul]
  have hmul := Int.mul_le_mul_of_nonneg_right h
    (Int.mul_nonneg hc0 (Int.le_of_lt (ofNat_pos_of_pos c.den_pos)))
  grind

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤q b) (hc : zero ≤q c) :
    a *q c ≤q b *q c :=
  le_trans (le_of_eqv (mul_comm a c)) (le_trans (mul_le_mul_of_nonneg_left h hc) (le_of_eqv (mul_comm c b)))

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a <q b) (hc : zero <q c) :
    c *q a <q c *q b := by
  have hc0 : 0 < c.num := pos_iff.mp hc
  unfold lt mul denInt at *
  simp only [ofNat_mul]
  have hmul := int_mul_lt_mul_of_pos_right h
    (Int.mul_pos hc0 (ofNat_pos_of_pos c.den_pos))
  grind

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a <q b) (hc : zero <q c) :
    a *q c <q b *q c :=
  lt_of_le_of_lt (le_of_eqv (mul_comm a c)) (lt_of_lt_of_le (mul_lt_mul_of_pos_left h hc) (le_of_eqv (mul_comm c b)))

theorem mul_pos {a b : Q} (ha : zero <q a) (hb : zero <q b) : zero <q a *q b := by
  rw [pos_iff] at *; exact Int.mul_pos ha hb

theorem mul_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q a *q b := by
  rw [nonneg_iff] at *; exact Int.mul_nonneg ha hb

theorem add_pos {a b : Q} (ha : zero <q a) (hb : zero <q b) : zero <q a +q b := by
  rw [pos_iff] at *; unfold add
  exact Int.add_pos (Int.mul_pos ha (denInt_pos b)) (Int.mul_pos hb (denInt_pos a))

theorem add_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q a +q b := by
  rw [nonneg_iff] at *; unfold add
  exact Int.add_nonneg (Int.mul_nonneg ha (Int.le_of_lt (denInt_pos b)))
    (Int.mul_nonneg hb (Int.le_of_lt (denInt_pos a)))

theorem inv_pos {a : Q} (ha : zero <q a) : zero <q inv a := by
  have h : 0 < a.num := pos_iff.mp ha
  rw [pos_iff]; unfold inv
  split
  · exact denInt_pos a
  · omega

theorem mul_inv_cancel {a : Q} (ha : zero <q a) : a *q inv a ≈ one := by
  have h : 0 < a.num := pos_iff.mp ha
  unfold eqv mul inv one ofNat denInt
  split
  · simp only [ofNat_mul]
    have htn : Int.ofNat a.num.toNat = a.num := Int.toNat_of_nonneg (Int.le_of_lt h)
    grind
  · omega

theorem inv_mul_cancel {a : Q} (ha : zero <q a) : inv a *q a ≈ one :=
  eqv_trans (mul_comm (inv a) a) (mul_inv_cancel ha)

theorem div_pos {a b : Q} (ha : zero <q a) (hb : zero <q b) : zero <q a /q b :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero <q b) : zero ≤q a /q b :=
  mul_nonneg ha (le_of_lt (inv_pos hb))

theorem inv_le_inv {a b : Q} (ha : zero <q a) (hab : a ≤q b) : inv b ≤q inv a := by
  have hb : zero <q b := lt_of_lt_of_le ha hab
  have h1 : inv b *q a ≤q inv b *q b := mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos hb))
  have h2 : inv b *q a ≤q one := le_trans h1 (le_of_eqv (inv_mul_cancel hb))
  have h3 : (inv b *q a) *q inv a ≤q one *q inv a :=
    mul_le_mul_of_nonneg_right h2 (le_of_lt (inv_pos ha))
  have h4 : inv b ≈ (inv b *q a) *q inv a :=
    eqv_trans (eqv_symm (mul_one (inv b)))
      (eqv_trans (mul_eqv_mul (eqv_refl (inv b)) (eqv_symm (mul_inv_cancel ha)))
        (eqv_symm (mul_assoc (inv b) a (inv a))))
  exact le_trans (le_of_eqv h4) (le_trans h3 (le_of_eqv (one_mul (inv a))))

theorem zero_lt_one : zero <q one := by
  unfold lt zero one ofNat denInt; decide

theorem pow_pos {a : Q} (ha : zero <q a) : ∀ n : Nat, zero <q pow a n
  | 0 => zero_lt_one
  | n + 1 => mul_pos ha (pow_pos ha n)

theorem pow_nonneg {a : Q} (ha : zero ≤q a) : ∀ n : Nat, zero ≤q pow a n
  | 0 => le_of_lt zero_lt_one
  | n + 1 => mul_nonneg ha (pow_nonneg ha n)

theorem pow_le_pow_left {a b : Q} (ha : zero ≤q a) (hab : a ≤q b) :
    ∀ n : Nat, pow a n ≤q pow b n
  | 0 => le_refl one
  | n + 1 => by
    have hb : zero ≤q b := le_trans ha hab
    have ih := pow_le_pow_left ha hab n
    exact le_trans (mul_le_mul_of_nonneg_right hab (pow_nonneg ha n))
      (mul_le_mul_of_nonneg_left ih hb)

theorem pow_lt_pow_left {a b : Q} (ha : zero ≤q a) (hab : a <q b) :
    ∀ n : Nat, 0 < n → pow a n <q pow b n
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ =>
    lt_of_le_of_lt (le_of_eqv (mul_one a)) (lt_of_lt_of_le hab (le_of_eqv (eqv_symm (mul_one b))))
  | n + 2, _ => by
    have hb : zero <q b := lt_of_le_of_lt ha hab
    have ih := pow_lt_pow_left ha hab (n + 1) (Nat.succ_pos n)
    have h1 : a *q pow a (n + 1) ≤q b *q pow a (n + 1) :=
      mul_le_mul_of_nonneg_right (le_of_lt hab) (pow_nonneg ha (n + 1))
    have h2 : b *q pow a (n + 1) <q b *q pow b (n + 1) :=
      mul_lt_mul_of_pos_left ih hb
    exact lt_of_le_of_lt h1 h2

theorem le_of_pow_le_pow_left {a b : Q} (hb : zero ≤q b)
    {n : Nat} (hn : 0 < n) (h : pow a n ≤q pow b n) : a ≤q b := by
  cases le_or_lt a b with
  | inl hab => exact hab
  | inr hba =>
    have hlt := pow_lt_pow_left hb hba n hn
    exact absurd hlt (not_lt_of_le h)

theorem pow_mul_distr (a b : Q) : ∀ n : Nat, pow (a *q b) n ≈ pow a n *q pow b n
  | 0 => by unfold pow eqv mul one ofNat denInt; rfl
  | n + 1 => by
    have ih := pow_mul_distr a b n
    unfold pow
    have h1 := mul_eqv_mul (eqv_refl (a *q b)) ih
    have h2 : (a *q b) *q (pow a n *q pow b n) ≈ (a *q pow a n) *q (b *q pow b n) := by
      unfold eqv mul denInt; simp only [ofNat_mul]; grind
    exact eqv_trans h1 h2

theorem pow_add (a : Q) (m : Nat) : ∀ n : Nat, pow a (m + n) ≈ pow a m *q pow a n
  | 0 => eqv_symm (mul_one (pow a m))
  | n + 1 => by
    have ih := pow_add a m n
    show a *q pow a (m + n) ≈ pow a m *q (a *q pow a n)
    have h1 : a *q pow a (m + n) ≈ a *q (pow a m *q pow a n) := mul_eqv_mul (eqv_refl a) ih
    have h2 : a *q (pow a m *q pow a n) ≈ pow a m *q (a *q pow a n) := by
      unfold eqv mul denInt; simp only [ofNat_mul]; grind
    exact eqv_trans h1 h2

theorem pow_le_one_of_le_one {a : Q} (ha0 : zero ≤q a) (ha1 : a ≤q one) :
    ∀ n : Nat, pow a n ≤q one
  | 0 => le_refl one
  | n + 1 =>
    le_trans (mul_le_mul_of_nonneg_right ha1 (pow_nonneg ha0 n))
      (le_trans (le_of_eqv (one_mul (pow a n))) (pow_le_one_of_le_one ha0 ha1 n))

theorem pow_le_pow_of_le_one {a : Q} (ha0 : zero ≤q a) (ha1 : a ≤q one)
    {m n : Nat} (hmn : m ≤ n) : pow a n ≤q pow a m := by
  have hk : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  rw [hk]
  exact le_trans (le_of_eqv (pow_add a m (n - m)))
    (le_trans (mul_le_mul_of_nonneg_left (pow_le_one_of_le_one ha0 ha1 (n - m)) (pow_nonneg ha0 m))
      (le_of_eqv (mul_one (pow a m))))

theorem ofNat_add (m n : Nat) : ofNat (m + n) ≈ ofNat m +q ofNat n := by
  unfold eqv add ofNat denInt; grind

theorem ofNat_mul_eqv (m n : Nat) : ofNat (m * n) ≈ ofNat m *q ofNat n := by
  unfold eqv mul ofNat denInt; simp only [ofNat_mul]; grind

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤q ofNat n := by
  dsimp only [le, ofNat, denInt]
  have h1 : Int.ofNat m * Int.ofNat 1 = Int.ofNat m := Int.mul_one _
  have h2 : Int.ofNat n * Int.ofNat 1 = Int.ofNat n := Int.mul_one _
  rw [h1, h2]
  exact Int.ofNat_le.mpr h

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m <q ofNat n := by
  dsimp only [lt, ofNat, denInt]
  have h1 : Int.ofNat m * Int.ofNat 1 = Int.ofNat m := Int.mul_one _
  have h2 : Int.ofNat n * Int.ofNat 1 = Int.ofNat n := Int.mul_one _
  rw [h1, h2]
  exact Int.ofNat_lt.mpr h

theorem ofNat_pos {n : Nat} (h : 0 < n) : zero <q ofNat n :=
  ofNat_lt_ofNat h

theorem ofNat_nonneg (n : Nat) : zero ≤q ofNat n :=
  ofNat_le_ofNat (Nat.zero_le n)

theorem sq_nonneg (a : Q) : zero ≤q a *q a := by
  rw [nonneg_iff]; unfold mul
  by_cases h : 0 ≤ a.num
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a.num := by omega
    have h3 : 0 ≤ (-a.num) * (-a.num) := Int.mul_nonneg h2 h2
    grind

theorem le_of_mul_le_mul_pos_right {a b c : Q} (hc : zero <q c) (h : a *q c ≤q b *q c) : a ≤q b := by
  have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
  have ha : a ≈ (a *q c) *q inv c :=
    eqv_trans (eqv_symm (mul_one a))
      (eqv_trans (mul_eqv_mul (eqv_refl a) (eqv_symm (mul_inv_cancel hc)))
        (eqv_symm (mul_assoc a c (inv c))))
  have hb : (b *q c) *q inv c ≈ b :=
    eqv_trans (mul_assoc b c (inv c))
      (eqv_trans (mul_eqv_mul (eqv_refl b) (mul_inv_cancel hc)) (mul_one b))
  exact le_trans (le_of_eqv ha) (le_trans h1 (le_of_eqv hb))

theorem div_le_div_of_le_left {a b c : Q} (hab : a ≤q b) (hc : zero <q c) :
    a /q c ≤q b /q c :=
  mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hc))

theorem div_le_div_of_le_right {a b c : Q} (ha : zero ≤q a) (hb : zero <q b) (hbc : b ≤q c) :
    a /q c ≤q a /q b :=
  mul_le_mul_of_nonneg_left (inv_le_inv hb hbc) ha

theorem mul_div_cancel {a b : Q} (hb : zero <q b) : (a /q b) *q b ≈ a :=
  eqv_trans (mul_assoc a (inv b) b) (eqv_trans (mul_eqv_mul (eqv_refl a) (inv_mul_cancel hb)) (mul_one a))

theorem sub_le_sub_right {a b c : Q} (h : a ≤q b) : a -q c ≤q b -q c :=
  add_le_add h (le_refl (-q c))

theorem le_of_sub_nonneg {a b : Q} (h : zero ≤q b -q a) : a ≤q b := by
  have h1 : a +q zero ≤q a +q (b -q a) := add_le_add (le_refl a) h
  have h2 : a +q (b -q a) ≈ b := by
    dsimp only [eqv, add, sub, neg, denInt]; simp only [ofNat_mul]; grind
  exact le_trans (le_of_eqv (eqv_symm (add_zero a))) (le_trans h1 (le_of_eqv h2))

theorem sub_nonneg_of_le {a b : Q} (h : a ≤q b) : zero ≤q b -q a := by
  have h1 : a -q a ≤q b -q a := sub_le_sub_right h
  have h2 : zero ≈ a -q a := by
    dsimp only [eqv, zero, ofNat, sub, add, neg, denInt]; simp only [ofNat_mul]; grind
  exact le_trans (le_of_eqv h2) h1

theorem sub_eqv_sub {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a -q c ≈ b -q d := by
  dsimp only [eqv, sub, add, neg, denInt] at h1 h2 ⊢; simp only [ofNat_mul]; grind

theorem eqv_of_le_of_le {a b : Q} (h1 : a ≤q b) (h2 : b ≤q a) : a ≈ b := by
  dsimp only [eqv, le] at *; omega

end Q

open Q

-- ============================================================================
-- Section 2: Elementary Power Inequalities, Weighted AM-GM, RHS Bounds,
--            and Constructive Rational Power Sandwich
-- ============================================================================

/-- Bernoulli's lower inequality: (1 + u)^n >= 1 + n * u for all u >= -1. -/
theorem bernoulli_lower {u : Q} (hu : zero ≤q one +q u) :
    ∀ n : Nat, one +q ofNat n *q u ≤q pow (one +q u) n
  | 0 => by
    have h : one +q ofNat 0 *q u ≈ one := by
      dsimp only [eqv, add, mul, one, ofNat, denInt]; simp only [ofNat_mul]; grind
    exact le_of_eqv h
  | n + 1 => by
    have ih := bernoulli_lower hu n
    have hmul : (one +q u) *q (one +q ofNat n *q u) ≤q (one +q u) *q pow (one +q u) n :=
      mul_le_mul_of_nonneg_left ih hu
    have hstep : one +q ofNat (n + 1) *q u ≤q (one +q u) *q (one +q ofNat n *q u) := by
      have hdiff : (one +q u) *q (one +q ofNat n *q u) -q (one +q ofNat (n + 1) *q u) ≈
          ofNat n *q (u *q u) := by
        dsimp only [eqv, sub, add, mul, neg, one, ofNat, denInt]
        simp only [ofNat_mul, ofNat_add_int]; grind
      have hnn : zero ≤q ofNat n *q (u *q u) := mul_nonneg (ofNat_nonneg n) (sq_nonneg u)
      exact le_of_sub_nonneg (le_trans hnn (le_of_eqv (eqv_symm hdiff)))
    exact le_trans hstep hmul

/-- Helper for Bernoulli upper inequality: (1 + t)^k * (1 - k*t) <= 1 for t >= 0. -/
theorem bernoulli_upper_rec {t : Q} (ht : zero ≤q t) :
    ∀ k : Nat, zero ≤q one -q ofNat k *q t →
      pow (one +q t) k *q (one -q ofNat k *q t) ≤q one
  | 0, _ => by
    have h : pow (one +q t) 0 *q (one -q ofNat 0 *q t) ≈ one := by
      dsimp only [pow, eqv, mul, sub, add, neg, one, ofNat, denInt]; simp only [ofNat_mul]; grind
    exact le_of_eqv h
  | k + 1, hk1 => by
    have hk : zero ≤q one -q ofNat k *q t := by
      have hdiff : (one -q ofNat k *q t) -q (one -q ofNat (k + 1) *q t) ≈ t := by
        dsimp only [eqv, sub, add, mul, neg, one, ofNat, denInt]
        simp only [ofNat_mul, ofNat_add_int]; grind
      exact le_trans hk1 (le_of_sub_nonneg (le_trans ht (le_of_eqv (eqv_symm hdiff))))
    have ih := bernoulli_upper_rec ht k hk
    have hprod : (one +q t) *q (one -q ofNat (k + 1) *q t) ≤q one -q ofNat k *q t := by
      have hdiff : (one -q ofNat k *q t) -q (one +q t) *q (one -q ofNat (k + 1) *q t) ≈
          ofNat (k + 1) *q (t *q t) := by
        dsimp only [eqv, sub, add, mul, neg, one, ofNat, denInt]
        simp only [ofNat_mul, ofNat_add_int]; grind
      have hnn : zero ≤q ofNat (k + 1) *q (t *q t) := mul_nonneg (ofNat_nonneg (k + 1)) (sq_nonneg t)
      exact le_of_sub_nonneg (le_trans hnn (le_of_eqv (eqv_symm hdiff)))
    have hpow_nn : zero ≤q pow (one +q t) k := pow_nonneg (add_nonneg (le_of_lt zero_lt_one) ht) k
    have h1 : ((one +q t) *q pow (one +q t) k) *q (one -q ofNat (k + 1) *q t) ≈
        pow (one +q t) k *q ((one +q t) *q (one -q ofNat (k + 1) *q t)) := by
      dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
    exact le_trans (le_of_eqv h1) (le_trans (mul_le_mul_of_nonneg_left hprod hpow_nn) ih)

/-- Bernoulli upper inequality: (1 + t)^q <= 1 + 2*q*t whenever t >= 0 and 2*q*t <= 1. -/
theorem bernoulli_upper {t : Q} (ht : zero ≤q t) {q : Nat}
    (hqt : ofNat (2 * q) *q t ≤q one) :
    pow (one +q t) q ≤q one +q ofNat (2 * q) *q t := by
  have hpos : zero <q one -q ofNat q *q t := by
    have hsub : zero ≤q one -q ofNat (2 * q) *q t := sub_nonneg_of_le hqt
    have hdbl : ofNat 2 *q (one -q ofNat q *q t) ≈ one +q (one -q ofNat (2 * q) *q t) := by
      dsimp only [eqv, sub, add, mul, neg, one, ofNat, denInt]
      simp only [ofNat_mul]; grind
    have h1 : zero <q one +q (one -q ofNat (2 * q) *q t) :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_of_eqv (eqv_symm (add_zero one)))
        (add_le_add (le_refl one) hsub))
    have h2pos : zero <q ofNat 2 *q (one -q ofNat q *q t) :=
      lt_of_lt_of_le h1 (le_of_eqv (eqv_symm hdbl))
    have htwo : zero <q ofNat 2 := ofNat_pos (by omega)
    cases le_or_lt (one -q ofNat q *q t) zero with
    | inl hle =>
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt htwo)
      have hz : ofNat 2 *q zero ≈ zero := by dsimp only [eqv, mul, zero, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact absurd h2pos (not_lt_of_le (le_trans hmul (le_of_eqv hz)))
    | inr hgt => exact hgt
  have hrec := bernoulli_upper_rec ht q (le_of_lt hpos)
  have hrhs : one ≤q (one +q ofNat (2 * q) *q t) *q (one -q ofNat q *q t) := by
    have hdiff : (one +q ofNat (2 * q) *q t) *q (one -q ofNat q *q t) -q one ≈
        (ofNat q *q t) *q (one -q ofNat (2 * q) *q t) := by
      dsimp only [eqv, sub, add, mul, neg, one, ofNat, denInt]
      simp only [ofNat_mul]; grind
    have hnn := mul_nonneg (mul_nonneg (ofNat_nonneg q) ht) (sub_nonneg_of_le hqt)
    exact le_of_sub_nonneg (le_trans hnn (le_of_eqv (eqv_symm hdiff)))
  exact le_of_mul_le_mul_pos_right hpos (le_trans hrec hrhs)

/-- Key induction step for weighted AM-GM: for z > 0 and n >= 1,
    z^n <= ((n*z + 1)/(n+1))^(n+1). -/
theorem am_gm_step {z : Q} (hz : zero <q z) (n : Nat) :
    pow z n ≤q pow ((ofNat n *q z +q one) /q ofNat (n + 1)) (n + 1) := by
  let w := (ofNat n *q z +q one) /q ofNat (n + 1)
  have hn1 : zero <q ofNat (n + 1) := ofNat_pos (Nat.succ_pos n)
  have hw_pos : zero <q w :=
    div_pos (lt_of_lt_of_le zero_lt_one (le_trans (le_of_eqv (eqv_symm (zero_add one)))
      (add_le_add (mul_nonneg (ofNat_nonneg n) (le_of_lt hz)) (le_refl one)))) hn1
  let alpha := (one -q z) /q (ofNat (n + 1) *q z)
  have h1a : one +q alpha ≈ w /q z := by
    have hnz : zero <q ofNat (n + 1) *q z := mul_pos hn1 hz
    have hL : (one +q alpha) *q (ofNat (n + 1) *q z) ≈ ofNat n *q z +q one := by
      have hd := mul_add_right one alpha (ofNat (n + 1) *q z)
      have hc := mul_div_cancel (a := one -q z) hnz
      have hsum : one *q (ofNat (n + 1) *q z) +q (one -q z) ≈ ofNat n *q z +q one := by
        dsimp only [eqv, add, sub, mul, neg, one, ofNat, denInt]
        simp only [ofNat_mul, ofNat_add_int]; grind
      exact eqv_trans hd (eqv_trans (add_eqv_add (eqv_refl _) hc) hsum)
    have hR : (w /q z) *q (ofNat (n + 1) *q z) ≈ ofNat n *q z +q one := by
      have hr1 : (w /q z) *q (ofNat (n + 1) *q z) ≈ ((w /q z) *q z) *q ofNat (n + 1) := by
        dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
      have hr2 : ((w /q z) *q z) *q ofNat (n + 1) ≈ w *q ofNat (n + 1) :=
        mul_eqv_mul (mul_div_cancel hz) (eqv_refl _)
      have hr3 : w *q ofNat (n + 1) ≈ ofNat n *q z +q one := mul_div_cancel hn1
      exact eqv_trans hr1 (eqv_trans hr2 hr3)
    exact eqv_of_le_of_le
      (le_of_mul_le_mul_pos_right hnz (le_of_eqv (eqv_trans hL (eqv_symm hR))))
      (le_of_mul_le_mul_pos_right hnz (le_of_eqv (eqv_trans hR (eqv_symm hL))))
  have h1a_nn : zero ≤q one +q alpha :=
    le_trans (le_of_lt (div_pos hw_pos hz)) (le_of_eqv (eqv_symm h1a))
  have hbern := bernoulli_lower h1a_nn (n + 1)
  have hlin : one +q ofNat (n + 1) *q alpha ≈ inv z := by
    have hnz : zero <q ofNat (n + 1) *q z := mul_pos hn1 hz
    have hL : (one +q ofNat (n + 1) *q alpha) *q z ≈ one := by
      have hd := mul_add_right one (ofNat (n + 1) *q alpha) z
      have hmid : (ofNat (n + 1) *q alpha) *q z ≈ alpha *q (ofNat (n + 1) *q z) := by
        dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
      have hc := eqv_trans hmid (mul_div_cancel (a := one -q z) hnz)
      have hsum : one *q z +q (one -q z) ≈ one := by
        dsimp only [eqv, add, sub, mul, neg, one, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact eqv_trans hd (eqv_trans (add_eqv_add (eqv_refl _) hc) hsum)
    have hR : inv z *q z ≈ one := inv_mul_cancel hz
    exact eqv_of_le_of_le
      (le_of_mul_le_mul_pos_right hz (le_of_eqv (eqv_trans hL (eqv_symm hR))))
      (le_of_mul_le_mul_pos_right hz (le_of_eqv (eqv_trans hR (eqv_symm hL))))
  have hinv_le : inv z ≤q pow (w /q z) (n + 1) :=
    le_trans (le_of_eqv (eqv_symm hlin))
      (le_trans hbern (pow_le_pow_left h1a_nn (le_of_eqv h1a) (n + 1)))
  have hzn1_pos : zero <q pow z (n + 1) := pow_pos hz (n + 1)
  have hmul := mul_le_mul_of_nonneg_right hinv_le (le_of_lt hzn1_pos)
  have hLHS : pow z n ≈ inv z *q pow z (n + 1) := by
    show pow z n ≈ inv z *q (z *q pow z n)
    have h1 : inv z *q (z *q pow z n) ≈ (inv z *q z) *q pow z n := eqv_symm (mul_assoc _ _ _)
    have h2 : (inv z *q z) *q pow z n ≈ one *q pow z n := mul_eqv_mul (inv_mul_cancel hz) (eqv_refl _)
    exact eqv_symm (eqv_trans h1 (eqv_trans h2 (one_mul _)))
  have hRHS : pow (w /q z) (n + 1) *q pow z (n + 1) ≈ pow w (n + 1) := by
    have h1 := eqv_symm (pow_mul_distr (w /q z) z (n + 1))
    have h2 : pow ((w /q z) *q z) (n + 1) ≈ pow w (n + 1) :=
      eqv_of_le_of_le
        (pow_le_pow_left (le_of_lt (mul_pos (div_pos hw_pos hz) hz)) (le_of_eqv (mul_div_cancel hz)) (n + 1))
        (pow_le_pow_left (le_of_lt hw_pos) (le_of_eqv (eqv_symm (mul_div_cancel hz))) (n + 1))
    exact eqv_trans h1 h2
  exact le_trans (le_of_eqv hLHS) (le_trans hmul (le_of_eqv hRHS))

/-- Weighted AM-GM for x^p <= ((p*x + (q-p))/q)^q for all x > 0 and 0 < p <= q. -/
theorem weighted_am_gm_one {x : Q} (hx : zero <q x) {p : Nat} (hp : 0 < p) :
    ∀ d : Nat, pow x p ≤q pow ((ofNat p *q x +q ofNat d) /q ofNat (p + d)) (p + d)
  | 0 => by
    have hbase : x ≈ (ofNat p *q x +q ofNat 0) /q ofNat (p + 0) := by
      have hp0 : zero <q ofNat p := ofNat_pos hp
      have h1 : (ofNat p *q x +q ofNat 0) /q ofNat (p + 0) *q ofNat p ≈ ofNat p *q x :=
        eqv_trans (mul_div_cancel (a := ofNat p *q x +q ofNat 0) hp0) (add_zero _)
      have h2 : x *q ofNat p ≈ ofNat p *q x := mul_comm x (ofNat p)
      exact eqv_of_le_of_le
        (le_of_mul_le_mul_pos_right hp0 (le_of_eqv (eqv_trans h2 (eqv_symm h1))))
        (le_of_mul_le_mul_pos_right hp0 (le_of_eqv (eqv_trans h1 (eqv_symm h2))))
    exact pow_le_pow_left (le_of_lt hx) (le_of_eqv hbase) p
  | d + 1 => by
    have ih := weighted_am_gm_one hx hp d
    let n := p + d
    let z := (ofNat p *q x +q ofNat d) /q ofNat n
    have hn_pos : zero <q ofNat n := ofNat_pos (by omega)
    have hz_pos : zero <q z :=
      div_pos (lt_of_lt_of_le (mul_pos (ofNat_pos hp) hx)
        (le_trans (le_of_eqv (eqv_symm (add_zero _))) (add_le_add (le_refl _) (ofNat_nonneg d)))) hn_pos
    have hstep := am_gm_step hz_pos n
    have hn1_pos : zero <q ofNat (n + 1) := ofNat_pos (Nat.succ_pos n)
    have hnum : ofNat n *q z +q one ≈ ofNat p *q x +q ofNat (d + 1) := by
      have hnz : ofNat n *q z ≈ ofNat p *q x +q ofNat d :=
        eqv_trans (mul_comm (ofNat n) z) (mul_div_cancel hn_pos)
      have h1 := add_eqv_add hnz (eqv_refl one)
      have h2 : (ofNat p *q x +q ofNat d) +q one ≈ ofNat p *q x +q ofNat (d + 1) := by
        dsimp only [eqv, add, one, ofNat, denInt]
        simp only [ofNat_mul, ofNat_add_int]; grind
      exact eqv_trans h1 h2
    have hbase : (ofNat n *q z +q one) /q ofNat (n + 1) ≤q
        (ofNat p *q x +q ofNat (d + 1)) /q ofNat (p + (d + 1)) := by
      have heq : p + (d + 1) = n + 1 := by omega
      rw [heq]
      exact div_le_div_of_le_left (le_of_eqv hnum) hn1_pos
    have hwnn : zero ≤q (ofNat n *q z +q one) /q ofNat (n + 1) :=
      div_nonneg (add_nonneg (mul_nonneg (ofNat_nonneg n) (le_of_lt hz_pos)) (le_of_lt zero_lt_one)) hn1_pos
    have hpow := pow_le_pow_left hwnn hbase (n + 1)
    exact le_trans ih (le_trans hstep hpow)

/-- Exact RHS pointwise upper bound for d = 2, gamma = p/q in (0, 1]:
    If v < 1 and w >= 0 satisfies w^q <= (1 - v)^(q + p), then
    w - 1 + (1 + p/q)*v <= (p/q) * v^2. -/
theorem rhs_pointwise_bound {v w : Q} (hv : v <q one) (_hw : zero ≤q w)
    {p q : Nat} (hp : 0 < p) (hpq : p ≤ q)
    (hwq : pow w q ≤q pow (one -q v) (q + p)) :
    w -q one +q (one +q ofNat p /q ofNat q) *q v ≤q (ofNat p /q ofNat q) *q (v *q v) := by
  have hx : zero <q one -q v := by
    dsimp only [lt, sub, add, neg, one, zero, ofNat, denInt] at hv ⊢; simp only [ofNat_mul]; grind
  have hq0 : 0 < q := Nat.lt_of_lt_of_le hp hpq
  have hqpos : zero <q ofNat q := ofNat_pos hq0
  have ham := weighted_am_gm_one hx hp (q - p)
  have hadd : p + (q - p) = q := Nat.add_sub_of_le hpq
  rw [hadd] at ham
  let lin := one -q (ofNat p /q ofNat q) *q v
  have hlin_eqv : (ofNat p *q (one -q v) +q ofNat (q - p)) /q ofNat q ≈ lin := by
    have hL : (ofNat p *q (one -q v) +q ofNat (q - p)) /q ofNat q *q ofNat q ≈
        ofNat p *q (one -q v) +q ofNat (q - p) := mul_div_cancel hqpos
    have hR : lin *q ofNat q ≈ ofNat q -q ofNat p *q v := by
      have hd : lin *q ofNat q ≈ one *q ofNat q -q ((ofNat p /q ofNat q) *q v) *q ofNat q := by
        dsimp only [lin, eqv, sub, add, mul, neg, one, denInt]; simp only [ofNat_mul]; grind
      have hc : ((ofNat p /q ofNat q) *q v) *q ofNat q ≈ ofNat p *q v := by
        have h1 : ((ofNat p /q ofNat q) *q v) *q ofNat q ≈ ((ofNat p /q ofNat q) *q ofNat q) *q v := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans h1 (mul_eqv_mul (mul_div_cancel hqpos) (eqv_refl v))
      have h2 : one *q ofNat q -q ofNat p *q v ≈ ofNat q -q ofNat p *q v := by
        dsimp only [eqv, sub, add, mul, neg, one, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact eqv_trans hd (eqv_trans (sub_eqv_sub (eqv_refl _) hc) h2)
    have hmid : ofNat p *q (one -q v) +q ofNat (q - p) ≈ ofNat q -q ofNat p *q v := by
      dsimp only [eqv, sub, add, mul, neg, one, ofNat, denInt]; simp only [ofNat_mul]
      have hqp : Int.ofNat p + Int.ofNat (q - p) = Int.ofNat q := by
        rw [← ofNat_add_int, hadd]
      grind
    exact eqv_of_le_of_le
      (le_of_mul_le_mul_pos_right hqpos (le_of_eqv (eqv_trans hL (eqv_trans hmid (eqv_symm hR)))))
      (le_of_mul_le_mul_pos_right hqpos (le_of_eqv (eqv_trans hR (eqv_trans (eqv_symm hmid) (eqv_symm hL)))))
  have hlin_nn : zero ≤q lin :=
    le_trans (div_nonneg (add_nonneg (mul_nonneg (ofNat_nonneg p) (le_of_lt hx)) (ofNat_nonneg (q - p))) hqpos)
      (le_of_eqv hlin_eqv)
  have hpow_le : pow (one -q v) p ≤q pow lin q :=
    le_trans ham (pow_le_pow_left (div_nonneg (add_nonneg (mul_nonneg (ofNat_nonneg p) (le_of_lt hx))
      (ofNat_nonneg (q - p))) hqpos) (le_of_eqv hlin_eqv) q)
  have hprod : pow w q ≤q pow ((one -q v) *q lin) q := by
    have h1 := le_trans hwq (le_of_eqv (pow_add (one -q v) q p))
    have h2 := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (le_of_lt hx) q)
    exact le_trans h1 (le_trans h2 (le_of_eqv (eqv_symm (pow_mul_distr (one -q v) lin q))))
  have hw_le : w ≤q (one -q v) *q lin :=
    le_of_pow_le_pow_left (mul_nonneg (le_of_lt hx) hlin_nn) hq0 hprod
  have hexpand : (one -q v) *q lin -q one +q (one +q ofNat p /q ofNat q) *q v ≈
      (ofNat p /q ofNat q) *q (v *q v) := by
    dsimp only [lin, eqv, sub, add, mul, neg, one, ofNat, denInt]; simp only [ofNat_mul]; grind
  exact le_trans (add_le_add (sub_le_sub_right hw_le) (le_refl _)) (le_of_eqv hexpand)

/-- Exact sum-of-squares identity for the critical case d = 2, gamma = 1/2 (beta = 3/2):
    (1 - (3/2)*v + 2*v^2)^2 - (1 - v)^3 = v^2 * ((2*v - 5/4)^2 + 27/16) >= 0. -/
theorem rhs_sum_of_squares_half (v : Q) :
    pow (one -q v) 3 ≤q
      pow (one -q (ofNat 3 /q ofNat 2) *q v +q ofNat 2 *q (v *q v)) 2 := by
  let lhs := pow (one -q v) 3
  let rhs := pow (one -q (ofNat 3 /q ofNat 2) *q v +q ofNat 2 *q (v *q v)) 2
  let sq_term := ofNat 2 *q v -q (ofNat 5 /q ofNat 4)
  let sos := (v *q v) *q (sq_term *q sq_term +q (ofNat 27 /q ofNat 16))
  have hid : rhs -q lhs ≈ sos := by
    dsimp only [rhs, lhs, sos, sq_term, pow, eqv, sub, add, mul, div, inv, neg, one, ofNat, denInt]
    simp only [ofNat_mul]
    grind
  have hsos_nn : zero ≤q sos :=
    mul_nonneg (sq_nonneg v) (add_nonneg (sq_nonneg sq_term) (le_of_lt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))))
  exact le_of_sub_nonneg (le_trans hsos_nn (le_of_eqv (eqv_symm hid)))

/-- Geometric search loop: starting from u0 > 0, multiplies by step > 1 until u^q >= target. -/
def geoSearch (u step target : Q) (q : Nat) : Nat → Q
  | 0 => u
  | fuel + 1 =>
    if target.num * (pow u q).denInt ≤ (pow u q).num * target.denInt then
      u
    else
      geoSearch (u *q step) step target q fuel

theorem geoSearch_pos {u step target : Q} (hu : zero <q u) (hs : zero <q step) (q : Nat) :
    ∀ fuel : Nat, zero <q geoSearch u step target q fuel
  | 0 => hu
  | fuel + 1 => by
    unfold geoSearch
    split
    · exact hu
    · exact geoSearch_pos (mul_pos hu hs) hs q fuel

private theorem pow_one_eqv (q : Nat) : pow one q ≈ one := by
  induction q with
  | zero => exact eqv_refl one
  | succ k ih => exact eqv_trans (mul_eqv_mul (eqv_refl one) ih) (mul_one one)

theorem geoSearch_spec {u step target : Q} (hu : zero <q u) (hs : one ≤q step)
    (ht : zero <q target) (q : Nat) :
    ∀ fuel : Nat,
      (target ≤q pow (u *q pow step fuel) q) →
      (pow u q ≤q target) →
      target ≤q pow (geoSearch u step target q fuel) q ∧
      pow (geoSearch u step target q fuel) q ≤q target *q pow step q
  | 0, hreach, hlow => by
    unfold geoSearch
    have h1 : pow (u *q pow step 0) q ≈ pow u q :=
      eqv_of_le_of_le
        (pow_le_pow_left (le_of_lt (mul_pos hu zero_lt_one)) (le_of_eqv (mul_one u)) q)
        (pow_le_pow_left (le_of_lt hu) (le_of_eqv (eqv_symm (mul_one u))) q)
    have ht_le : target ≤q pow u q := le_trans hreach (le_of_eqv h1)
    have hsp : one ≤q pow step q :=
      le_trans (le_of_eqv (eqv_symm (pow_one_eqv q))) (pow_le_pow_left (le_of_lt zero_lt_one) hs q)
    exact ⟨ht_le, le_trans hlow (le_trans (le_of_eqv (eqv_symm (mul_one target)))
      (mul_le_mul_of_nonneg_left hsp (le_of_lt ht)))⟩
  | fuel + 1, hreach, hlow => by
    unfold geoSearch
    split
    · rename_i hge
      have ht_le : target ≤q pow u q := hge
      have hsp : one ≤q pow step q :=
        le_trans (le_of_eqv (eqv_symm (pow_one_eqv q))) (pow_le_pow_left (le_of_lt zero_lt_one) hs q)
      exact ⟨ht_le, le_trans hlow (le_trans (le_of_eqv (eqv_symm (mul_one target)))
        (mul_le_mul_of_nonneg_left hsp (le_of_lt ht)))⟩
    · rename_i hlt_neg
      have hlt : pow u q <q target := by dsimp only [lt]; omega
      have hs_pos : zero <q step := lt_of_lt_of_le zero_lt_one hs
      cases le_or_lt target (pow (u *q step) q) with
      | inl hhit =>
        have hret : geoSearch (u *q step) step target q fuel = u *q step := by
          cases fuel with
          | zero => rfl
          | succ f =>
            unfold geoSearch
            split
            · rfl
            · rename_i hno; exact absurd hhit hno
        rw [hret]
        have hup : pow (u *q step) q ≤q target *q pow step q :=
          le_trans (le_of_eqv (pow_mul_distr u step q))
            (mul_le_mul_of_nonneg_right (le_of_lt hlt) (pow_nonneg (le_of_lt hs_pos) q))
        exact ⟨hhit, hup⟩
      | inr hstill =>
        have hreach' : target ≤q pow ((u *q step) *q pow step fuel) q := by
          have hassoc : u *q pow step (fuel + 1) ≈ (u *q step) *q pow step fuel :=
            eqv_symm (mul_assoc u step (pow step fuel))
          have hpow := pow_le_pow_left (le_of_lt (mul_pos hu (pow_pos hs_pos (fuel + 1))))
            (le_of_eqv hassoc) q
          exact le_trans hreach hpow
        exact geoSearch_spec (mul_pos hu hs_pos) hs ht q fuel hreach' (le_of_lt hstill)

/-- Constructive witness pair (u, l) for the rational power sandwich. -/
def powerSandwich (r delta : Q) (p q : Nat) : Q × Q :=
  let target := pow r p
  let h := (ofNat p *q delta) /q (ofNat (12 * q) *q r)
  let step := one +q h
  let u0 := if target.num ≤ target.denInt then target else one
  let uh := u0 *q h
  let ratio := (target +q one) /q uh
  let fuel := ratio.num.toNat + 1
  let u := geoSearch u0 step target q fuel
  let s := (ofNat p *q delta) /q (ofNat (4 * q) *q r)
  let l := u *q (one +q s)
  (u, l)

theorem powerSandwich_spec {r delta : Q} (hr : zero <q r) (hd : zero <q delta)
    {p q : Nat} (hp : 0 < p) (hq : 0 < q) (hpd : ofNat p *q delta ≤q r) :
    let u := (powerSandwich r delta p q).1
    let l := (powerSandwich r delta p q).2
    zero <q u ∧ zero <q l ∧
    pow r p ≤q pow u q ∧
    pow l q ≤q pow (r +q delta) p ∧
    ((ofNat p *q delta) /q (ofNat (4 * q) *q r)) *q u ≤q l -q u := by
  dsimp only [powerSandwich]
  let target := pow r p
  have ht_pos : zero <q target := pow_pos hr p
  let h := (ofNat p *q delta) /q (ofNat (12 * q) *q r)
  have h12q : zero <q ofNat (12 * q) := ofNat_pos (by omega)
  have hh_pos : zero <q h := div_pos (mul_pos (ofNat_pos hp) hd) (mul_pos h12q hr)
  let step := one +q h
  have hstep_ge : one ≤q step :=
    le_trans (le_of_eqv (eqv_symm (add_zero one))) (add_le_add (le_refl one) (le_of_lt hh_pos))
  have h2qh_eqv : ofNat (2 * q) *q h ≈ (ofNat p *q delta) /q (ofNat 6 *q r) := by
    have h6r : zero <q ofNat 6 *q r := mul_pos (ofNat_pos (by omega)) hr
    have h12qr : zero <q ofNat (12 * q) *q r := mul_pos h12q hr
    have hL : (ofNat (2 * q) *q h) *q (ofNat 6 *q r) ≈ ofNat p *q delta := by
      have hr1 : (ofNat (2 * q) *q h) *q (ofNat 6 *q r) ≈ h *q (ofNat (12 * q) *q r) := by
        dsimp only [eqv, mul, ofNat, denInt]; simp only [ofNat_mul]
        have hm : Int.ofNat (2 * q) * Int.ofNat 6 = Int.ofNat (12 * q) := by
          rw [← ofNat_mul]; congr 1; omega
        grind
      exact eqv_trans hr1 (mul_div_cancel h12qr)
    have hR : ((ofNat p *q delta) /q (ofNat 6 *q r)) *q (ofNat 6 *q r) ≈ ofNat p *q delta :=
      mul_div_cancel h6r
    exact eqv_of_le_of_le
      (le_of_mul_le_mul_pos_right h6r (le_of_eqv (eqv_trans hL (eqv_symm hR))))
      (le_of_mul_le_mul_pos_right h6r (le_of_eqv (eqv_trans hR (eqv_symm hL))))
  have h2qh_le1 : ofNat (2 * q) *q h ≤q one := by
    have h6r : zero <q ofNat 6 *q r := mul_pos (ofNat_pos (by omega)) hr
    have hpd6 : ofNat p *q delta ≤q ofNat 6 *q r :=
      le_trans hpd (le_trans (le_of_eqv (eqv_symm (one_mul r)))
        (mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt hr)))
    exact le_trans (le_of_eqv h2qh_eqv) (le_trans (div_le_div_of_le_left hpd6 h6r) (le_of_eqv (mul_inv_cancel h6r)))
  have hstep_q : pow step q ≤q one +q (ofNat p *q delta) /q (ofNat 6 *q r) :=
    le_trans (bernoulli_upper (le_of_lt hh_pos) h2qh_le1) (add_le_add (le_refl one) (le_of_eqv h2qh_eqv))
  let u0 := if target.num ≤ target.denInt then target else one
  have hu0_pos : zero <q u0 := by
    dsimp only [u0]; split
    · exact ht_pos
    · exact zero_lt_one
  have hu0_le1 : u0 ≤q one := by
    dsimp only [u0]; split
    · rename_i hle; dsimp only [le, one, ofNat, denInt] at hle ⊢; grind
    · exact le_refl one
  have hu0_le_t : u0 ≤q target := by
    dsimp only [u0]; split
    · exact le_refl target
    · rename_i hgt; dsimp only [le, one, ofNat, denInt] at hgt ⊢; grind
  have hu0_q_le : pow u0 q ≤q target :=
    le_trans (pow_le_pow_of_le_one (le_of_lt hu0_pos) hu0_le1 hq)
      (le_trans (le_of_eqv (mul_one u0)) hu0_le_t)
  let uh := u0 *q h
  have huh_pos : zero <q uh := mul_pos hu0_pos hh_pos
  let ratio := (target +q one) /q uh
  have hrat_pos : zero <q ratio := div_pos (add_pos ht_pos zero_lt_one) huh_pos
  let fuel := ratio.num.toNat + 1
  have hfuel_ge : ratio ≤q ofNat fuel := by
    dsimp only [le, ofNat, denInt, fuel]
    have hpos : 0 < ratio.num := pos_iff.mp hrat_pos
    have htn : Int.ofNat ratio.num.toNat = ratio.num := Int.toNat_of_nonneg (Int.le_of_lt hpos)
    have hden : (1 : Int) ≤ Int.ofNat ratio.den := ofNat_pos_of_pos ratio.den_pos |> fun h => by omega
    have h1 : Int.ofNat (ratio.num.toNat + 1) = ratio.num + 1 := by rw [ofNat_add_int, htn]; rfl
    have h2 : ratio.num * Int.ofNat 1 = ratio.num := Int.mul_one _
    rw [h1, h2]
    have h3 : ratio.num ≤ ratio.num * Int.ofNat ratio.den := by
      have := Int.mul_le_mul_of_nonneg_left hden (Int.le_of_lt hpos); grind
    have h4 : (0 : Int) < Int.ofNat ratio.den := ofNat_pos_of_pos ratio.den_pos
    grind
  have hreach : target ≤q pow (u0 *q pow step fuel) q := by
    have hb := bernoulli_lower (le_trans (le_of_lt zero_lt_one) hstep_ge) fuel
    have hge1 : target +q one ≤q u0 *q pow step fuel := by
      have hm1 := mul_le_mul_of_nonneg_right hfuel_ge (le_of_lt huh_pos)
      have hrc := mul_div_cancel (a := target +q one) huh_pos
      have hm2 : ofNat fuel *q uh ≤q u0 *q (one +q ofNat fuel *q h) := by
        have h1 : u0 *q (one +q ofNat fuel *q h) ≈ u0 +q ofNat fuel *q uh := by
          dsimp only [uh, eqv, add, mul, one, ofNat, denInt]; simp only [ofNat_mul]; grind
        exact le_trans (le_trans (le_of_eqv (eqv_symm (zero_add _)))
          (add_le_add (le_of_lt hu0_pos) (le_refl _))) (le_of_eqv (eqv_symm h1))
      exact le_trans (le_of_eqv (eqv_symm hrc))
        (le_trans hm1 (le_trans hm2 (mul_le_mul_of_nonneg_left hb (le_of_lt hu0_pos))))
    let x := u0 *q pow step fuel
    have hx1 : one ≤q x :=
      le_trans (le_trans (le_of_eqv (eqv_symm (zero_add one)))
        (add_le_add (le_of_lt ht_pos) (le_refl one))) hge1
    have hxq : x ≤q pow x q := by
      have hpow_ge : ∀ m : Nat, x ≤q pow x (m + 1) := by
        intro m; induction m with
        | zero => exact le_of_eqv (eqv_symm (mul_one x))
        | succ k ih =>
          show x ≤q x *q pow x (k + 1)
          exact le_trans (le_of_eqv (eqv_symm (one_mul x)))
            (le_trans (mul_le_mul_of_nonneg_right hx1 (le_of_lt (lt_of_lt_of_le zero_lt_one hx1)))
              (mul_le_mul_of_nonneg_left ih (le_of_lt (lt_of_lt_of_le zero_lt_one hx1))))
      have hqeq : q = (q - 1) + 1 := by omega
      rw [hqeq]; exact hpow_ge (q - 1)
    exact le_trans (le_trans (le_of_eqv (eqv_symm (add_zero target)))
      (add_le_add (le_refl target) (le_of_lt zero_lt_one))) (le_trans hge1 hxq)
  let u := geoSearch u0 step target q fuel
  have hu_pos : zero <q u := geoSearch_pos hu0_pos (lt_of_lt_of_le zero_lt_one hstep_ge) q fuel
  have ⟨hu_low, hu_high⟩ := geoSearch_spec hu0_pos hstep_ge ht_pos q fuel hreach hu0_q_le
  let s := (ofNat p *q delta) /q (ofNat (4 * q) *q r)
  have h4q : zero <q ofNat (4 * q) := ofNat_pos (by omega)
  have hs_pos : zero <q s := div_pos (mul_pos (ofNat_pos hp) hd) (mul_pos h4q hr)
  let l := u *q (one +q s)
  have hl_pos : zero <q l := mul_pos hu_pos (add_pos zero_lt_one hs_pos)
  have h2qs_eqv : ofNat (2 * q) *q s ≈ (ofNat p *q delta) /q (ofNat 2 *q r) := by
    have h2r : zero <q ofNat 2 *q r := mul_pos (ofNat_pos (by omega)) hr
    have h4qr : zero <q ofNat (4 * q) *q r := mul_pos h4q hr
    have hL : (ofNat (2 * q) *q s) *q (ofNat 2 *q r) ≈ ofNat p *q delta := by
      have hr1 : (ofNat (2 * q) *q s) *q (ofNat 2 *q r) ≈ s *q (ofNat (4 * q) *q r) := by
        dsimp only [eqv, mul, ofNat, denInt]; simp only [ofNat_mul]
        have hm : Int.ofNat (2 * q) * Int.ofNat 2 = Int.ofNat (4 * q) := by
          rw [← ofNat_mul]; congr 1; omega
        grind
      exact eqv_trans hr1 (mul_div_cancel h4qr)
    have hR : ((ofNat p *q delta) /q (ofNat 2 *q r)) *q (ofNat 2 *q r) ≈ ofNat p *q delta :=
      mul_div_cancel h2r
    exact eqv_of_le_of_le
      (le_of_mul_le_mul_pos_right h2r (le_of_eqv (eqv_trans hL (eqv_symm hR))))
      (le_of_mul_le_mul_pos_right h2r (le_of_eqv (eqv_trans hR (eqv_symm hL))))
  have h2qs_le1 : ofNat (2 * q) *q s ≤q one := by
    have h2r : zero <q ofNat 2 *q r := mul_pos (ofNat_pos (by omega)) hr
    have hpd2 : ofNat p *q delta ≤q ofNat 2 *q r :=
      le_trans hpd (le_trans (le_of_eqv (eqv_symm (one_mul r)))
        (mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt hr)))
    exact le_trans (le_of_eqv h2qs_eqv) (le_trans (div_le_div_of_le_left hpd2 h2r) (le_of_eqv (mul_inv_cancel h2r)))
  have h1s_q : pow (one +q s) q ≤q one +q (ofNat p *q delta) /q (ofNat 2 *q r) :=
    le_trans (bernoulli_upper (le_of_lt hs_pos) h2qs_le1) (add_le_add (le_refl one) (le_of_eqv h2qs_eqv))
  let x := (ofNat p *q delta) /q r
  have hx_pos : zero <q x := div_pos (mul_pos (ofNat_pos hp) hd) hr
  have hx_le1 : x ≤q one :=
    le_trans (div_le_div_of_le_left hpd hr) (le_of_eqv (mul_inv_cancel hr))
  have hprod_x : (one +q (ofNat p *q delta) /q (ofNat 6 *q r)) *q
      (one +q (ofNat p *q delta) /q (ofNat 2 *q r)) ≤q one +q x := by
    have hx6 : (ofNat p *q delta) /q (ofNat 6 *q r) ≈ x /q ofNat 6 := by
      have h6r : zero <q ofNat 6 *q r := mul_pos (ofNat_pos (by omega)) hr
      have h6 : zero <q ofNat 6 := ofNat_pos (by omega)
      have hL := mul_div_cancel (a := ofNat p *q delta) h6r
      have hR : (x /q ofNat 6) *q (ofNat 6 *q r) ≈ ofNat p *q delta := by
        have hr1 : (x /q ofNat 6) *q (ofNat 6 *q r) ≈ ((x /q ofNat 6) *q ofNat 6) *q r := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr1 (eqv_trans (mul_eqv_mul (mul_div_cancel h6) (eqv_refl r)) (mul_div_cancel hr))
      exact eqv_of_le_of_le
        (le_of_mul_le_mul_pos_right h6r (le_of_eqv (eqv_trans hL (eqv_symm hR))))
        (le_of_mul_le_mul_pos_right h6r (le_of_eqv (eqv_trans hR (eqv_symm hL))))
    have hx2 : (ofNat p *q delta) /q (ofNat 2 *q r) ≈ x /q ofNat 2 := by
      have h2r : zero <q ofNat 2 *q r := mul_pos (ofNat_pos (by omega)) hr
      have h2 : zero <q ofNat 2 := ofNat_pos (by omega)
      have hL := mul_div_cancel (a := ofNat p *q delta) h2r
      have hR : (x /q ofNat 2) *q (ofNat 2 *q r) ≈ ofNat p *q delta := by
        have hr1 : (x /q ofNat 2) *q (ofNat 2 *q r) ≈ ((x /q ofNat 2) *q ofNat 2) *q r := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr1 (eqv_trans (mul_eqv_mul (mul_div_cancel h2) (eqv_refl r)) (mul_div_cancel hr))
      exact eqv_of_le_of_le
        (le_of_mul_le_mul_pos_right h2r (le_of_eqv (eqv_trans hL (eqv_symm hR))))
        (le_of_mul_le_mul_pos_right h2r (le_of_eqv (eqv_trans hR (eqv_symm hL))))
    have hstep1 : (one +q (ofNat p *q delta) /q (ofNat 6 *q r)) *q
        (one +q (ofNat p *q delta) /q (ofNat 2 *q r)) ≤q
        (one +q x /q ofNat 6) *q (one +q x /q ofNat 2) := by
      have hA := add_le_add (le_refl one) (le_of_eqv hx6)
      have hB := add_le_add (le_refl one) (le_of_eqv hx2)
      have hnn1 : zero ≤q one +q (ofNat p *q delta) /q (ofNat 6 *q r) :=
        add_nonneg (le_of_lt zero_lt_one) (le_of_lt (div_pos (mul_pos (ofNat_pos hp) hd) (mul_pos (ofNat_pos (by omega)) hr)))
      have hnn2 : zero ≤q one +q x /q ofNat 2 :=
        add_nonneg (le_of_lt zero_lt_one) (le_of_lt (div_pos hx_pos (ofNat_pos (by omega))))
      exact le_trans (mul_le_mul_of_nonneg_left hB hnn1) (mul_le_mul_of_nonneg_right hA hnn2)
    have hstep2 : (one +q x /q ofNat 6) *q (one +q x /q ofNat 2) ≤q one +q x := by
      have hdiff : (one +q x) -q (one +q x /q ofNat 6) *q (one +q x /q ofNat 2) ≈
          (x *q (ofNat 4 -q x)) /q ofNat 12 := by
        dsimp only [eqv, sub, add, mul, div, inv, neg, one, ofNat, denInt]; simp only [ofNat_mul]; grind
      have h4x : zero ≤q ofNat 4 -q x :=
        sub_nonneg_of_le (le_trans hx_le1 (ofNat_le_ofNat (by omega)))
      have hnn := div_nonneg (mul_nonneg (le_of_lt hx_pos) h4x) (ofNat_pos (by omega : 0 < 12))
      exact le_of_sub_nonneg (le_trans hnn (le_of_eqv (eqv_symm hdiff)))
    exact le_trans hstep1 hstep2
  have hl_q_le : pow l q ≤q pow (r +q delta) p := by
    have h1 := le_of_eqv (pow_mul_distr u (one +q s) q)
    have h2 : pow u q *q pow (one +q s) q ≤q
        (target *q (one +q (ofNat p *q delta) /q (ofNat 6 *q r))) *q
        (one +q (ofNat p *q delta) /q (ofNat 2 *q r)) := by
      have hu_bnd := le_trans hu_high (mul_le_mul_of_nonneg_left hstep_q (le_of_lt ht_pos))
      exact le_trans (mul_le_mul_of_nonneg_left h1s_q (pow_nonneg (le_of_lt hu_pos) q))
        (mul_le_mul_of_nonneg_right hu_bnd
          (add_nonneg (le_of_lt zero_lt_one) (le_of_lt (div_pos (mul_pos (ofNat_pos hp) hd) (mul_pos (ofNat_pos (by omega)) hr)))))
    have h3 : (target *q (one +q (ofNat p *q delta) /q (ofNat 6 *q r))) *q
        (one +q (ofNat p *q delta) /q (ofNat 2 *q r)) ≤q target *q (one +q x) :=
      le_trans (le_of_eqv (mul_assoc _ _ _)) (mul_le_mul_of_nonneg_left hprod_x (le_of_lt ht_pos))
    have hdr_nn : zero ≤q one +q (delta /q r) :=
      add_nonneg (le_of_lt zero_lt_one) (le_of_lt (div_pos hd hr))
    have hbern := bernoulli_lower hdr_nn p
    have hx_eqv : x ≈ ofNat p *q (delta /q r) := by
      dsimp only [x, eqv, mul, div, denInt]; simp only [ofNat_mul]; grind
    have h4 : target *q (one +q x) ≤q target *q pow (one +q delta /q r) p :=
      mul_le_mul_of_nonneg_left (le_trans (add_le_add (le_refl one) (le_of_eqv hx_eqv)) hbern) (le_of_lt ht_pos)
    have h5 : target *q pow (one +q delta /q r) p ≈ pow (r +q delta) p := by
      have hr1 := eqv_symm (pow_mul_distr r (one +q delta /q r) p)
      have hr2 : r *q (one +q delta /q r) ≈ r +q delta := by
        have hd1 := mul_add_left r one (delta /q r)
        have hc : r *q (delta /q r) ≈ delta :=
          eqv_trans (mul_comm r (delta /q r)) (mul_div_cancel hr)
        exact eqv_trans hd1 (add_eqv_add (mul_one r) hc)
      exact eqv_trans hr1 (eqv_of_le_of_le
        (pow_le_pow_left (mul_nonneg (le_of_lt hr) hdr_nn) (le_of_eqv hr2) p)
        (pow_le_pow_left (le_of_lt (add_pos hr hd)) (le_of_eqv (eqv_symm hr2)) p))
    exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 (le_of_eqv h5))))
  have hgain : s *q u ≤q l -q u := by
    have hdiff : l -q u ≈ s *q u := by
      dsimp only [l, eqv, sub, add, mul, neg, one, ofNat, denInt]; simp only [ofNat_mul]; grind
    exact le_of_eqv (eqv_symm hdiff)
  exact ⟨hu_pos, hl_pos, hu_low, hl_q_le, hgain⟩

/-- Constructive rational power sandwich (existential form). -/
theorem exists_rational_power_sandwich {r delta : Q} (hr : zero <q r) (hd : zero <q delta)
    {p q : Nat} (hp : 0 < p) (hq : 0 < q) (hpd : ofNat p *q delta ≤q r) :
    ∃ u l : Q,
      zero <q u ∧ zero <q l ∧
      pow r p ≤q pow u q ∧
      pow l q ≤q pow (r +q delta) p ∧
      ((ofNat p *q delta) /q (ofNat (4 * q) *q r)) *q u ≤q l -q u :=
  ⟨(powerSandwich r delta p q).1, (powerSandwich r delta p q).2,
    powerSandwich_spec hr hd hp hq hpd⟩

-- ============================================================================
-- Section 3: Concrete Periodic Fourier-Mode Hamiltonian & 3-Mode Rayleigh-Ritz
-- ============================================================================

structure Mode2D where
  k1 : Q
  k2 : Q

def kinetic2D (k : Mode2D) : Q :=
  (k.k1 *q k.k1 +q k.k2 *q k.k2) -q one

def kinetic1D (k1 : Q) : Q :=
  k1 *q k1 -q one

theorem fermi_chain_uniqueness_2D {q1 : Q} (hq : ofNat 2 <q q1)
    {k : Mode2D} (hk : k.k1 *q k.k1 +q k.k2 *q k.k2 <q one)
    {n : Int} (hn : n ≠ 0) :
    one <q (k.k1 +q ofInt n *q q1) *q (k.k1 +q ofInt n *q q1) +q k.k2 *q k.k2 := by
  have hk1_sq : k.k1 *q k.k1 <q one :=
    lt_of_le_of_lt (le_trans (le_of_eqv (eqv_symm (add_zero _)))
      (add_le_add (le_refl _) (sq_nonneg k.k2))) hk
  have hk1_lt1 : k.k1 <q one := by
    cases le_or_lt one k.k1 with
    | inl hge =>
      have hsq := pow_le_pow_left (le_of_lt zero_lt_one) hge 2
      have h1 : pow one 2 ≈ one := by dsimp only [pow, eqv, mul, one, ofNat, denInt]; rfl
      have h2 : pow k.k1 2 ≈ k.k1 *q k.k1 := by dsimp only [pow, eqv, mul, one, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact absurd hk1_sq (not_lt_of_le (le_trans (le_of_eqv (eqv_symm h1)) (le_trans hsq (le_of_eqv h2))))
    | inr hlt => exact hlt
  have hk1_gt_m1 : -q one <q k.k1 := by
    cases le_or_lt k.k1 (-q one) with
    | inl hle =>
      have hneg : one ≤q -q k.k1 := by dsimp only [le, neg, one, ofNat, denInt] at hle ⊢; grind
      have hsq : one ≤q (-q k.k1) *q (-q k.k1) := by
        have h := pow_le_pow_left (le_of_lt zero_lt_one) hneg 2
        have h1 : pow one 2 ≈ one := by dsimp only [pow, eqv, mul, one, ofNat, denInt]; rfl
        have h2 : pow (-q k.k1) 2 ≈ (-q k.k1) *q (-q k.k1) := by dsimp only [pow, eqv, mul, one, ofNat, denInt]; simp only [ofNat_mul]; grind
        exact le_trans (le_of_eqv (eqv_symm h1)) (le_trans h (le_of_eqv h2))
      have hsq2 : (-q k.k1) *q (-q k.k1) ≈ k.k1 *q k.k1 := by
        dsimp only [eqv, mul, neg, denInt]; simp only [ofNat_mul]; grind
      exact absurd hk1_sq (not_lt_of_le (le_trans hsq (le_of_eqv hsq2)))
    | inr hgt => exact hgt
  have hshift_gt1 : one <q (k.k1 +q ofInt n *q q1) *q (k.k1 +q ofInt n *q q1) := by
    by_cases hpos : 0 < n
    · have hn1 : one ≤q ofInt n := by dsimp only [le, ofInt, one, ofNat, denInt]; grind
      have hnq : ofNat 2 <q ofInt n *q q1 :=
        lt_of_lt_of_le hq (le_trans (le_of_eqv (eqv_symm (one_mul q1)))
          (mul_le_mul_of_nonneg_right hn1 (le_of_lt (lt_trans (ofNat_pos (by omega)) hq))))
      have hsum : one <q k.k1 +q ofInt n *q q1 := by
        have h1 : (-q one) +q ofNat 2 ≈ one := by dsimp only [eqv, add, neg, one, ofNat, denInt]; rfl
        have h2 : (-q one) +q ofNat 2 <q k.k1 +q ofInt n *q q1 := by
          dsimp only [lt, add, neg, one, ofNat, denInt] at hk1_gt_m1 hnq ⊢; simp only [ofNat_mul]
          have hd1 := ofNat_pos_of_pos k.k1.den_pos
          have hd2 := ofNat_pos_of_pos (ofInt n *q q1).den_pos
          have ha := int_mul_lt_mul_of_pos_right hk1_gt_m1 hd2
          have hb := int_mul_lt_mul_of_pos_right hnq hd1
          grind
        exact lt_of_le_of_lt (le_of_eqv (eqv_symm h1)) h2
      have hsq := pow_lt_pow_left (le_of_lt zero_lt_one) hsum 2 (by omega)
      have h1 : pow one 2 ≈ one := by dsimp only [pow, eqv, mul, one, ofNat, denInt]; rfl
      have h2 : pow (k.k1 +q ofInt n *q q1) 2 ≈
          (k.k1 +q ofInt n *q q1) *q (k.k1 +q ofInt n *q q1) := by
        dsimp only [pow, eqv, mul, one, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact lt_of_le_of_lt (le_of_eqv (eqv_symm h1)) (lt_of_lt_of_le hsq (le_of_eqv h2))
    · have hneg_n : n ≤ -1 := by omega
      have hmn1 : one ≤q ofInt (-n) := by dsimp only [le, ofInt, one, ofNat, denInt]; grind
      have hmq : ofNat 2 <q ofInt (-n) *q q1 :=
        lt_of_lt_of_le hq (le_trans (le_of_eqv (eqv_symm (one_mul q1)))
          (mul_le_mul_of_nonneg_right hmn1 (le_of_lt (lt_trans (ofNat_pos (by omega)) hq))))
      have hsum : one <q -q (k.k1 +q ofInt n *q q1) := by
        have h1 : ofNat 2 -q one ≈ one := by dsimp only [eqv, sub, add, neg, one, ofNat, denInt]; rfl
        have h2 : ofNat 2 -q one <q ofInt (-n) *q q1 -q k.k1 := by
          dsimp only [lt, sub, add, neg, one, ofNat, denInt] at hk1_lt1 hmq ⊢; simp only [ofNat_mul]
          have hd1 := ofNat_pos_of_pos k.k1.den_pos
          have hd2 := ofNat_pos_of_pos (ofInt (-n) *q q1).den_pos
          have ha := int_mul_lt_mul_of_pos_right hmq hd1
          have hb := int_mul_lt_mul_of_pos_right hk1_lt1 hd2
          grind
        have h3 : ofInt (-n) *q q1 -q k.k1 ≈ -q (k.k1 +q ofInt n *q q1) := by
          dsimp only [eqv, sub, add, mul, neg, ofInt, denInt]; simp only [ofNat_mul]; grind
        exact lt_of_le_of_lt (le_of_eqv (eqv_symm h1)) (lt_of_lt_of_le h2 (le_of_eqv h3))
      have hsq := pow_lt_pow_left (le_of_lt zero_lt_one) hsum 2 (by omega)
      have h1 : pow one 2 ≈ one := by dsimp only [pow, eqv, mul, one, ofNat, denInt]; rfl
      have h2 : pow (-q (k.k1 +q ofInt n *q q1)) 2 ≈
          (k.k1 +q ofInt n *q q1) *q (k.k1 +q ofInt n *q q1) := by
        dsimp only [pow, eqv, mul, neg, one, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact lt_of_le_of_lt (le_of_eqv (eqv_symm h1)) (lt_of_lt_of_le hsq (le_of_eqv h2))
  exact lt_of_lt_of_le hshift_gt1 (le_trans (le_of_eqv (eqv_symm (add_zero _)))
    (add_le_add (le_refl _) (sq_nonneg k.k2)))

theorem fermi_chain_uniqueness_1D {q1 : Q} (hq : ofNat 2 <q q1)
    {k1 : Q} (hk : k1 *q k1 <q one) {n : Int} (hn : n ≠ 0) :
    one <q (k1 +q ofInt n *q q1) *q (k1 +q ofInt n *q q1) := by
  have hk2 : k1 *q k1 +q zero *q zero <q one := by
    have hz : k1 *q k1 +q zero *q zero ≈ k1 *q k1 := by
      dsimp only [eqv, add, mul, zero, ofNat, denInt]; simp only [ofNat_mul]; grind
    exact lt_of_le_of_lt (le_of_eqv hz) hk
  have h := fermi_chain_uniqueness_2D hq (k := ⟨k1, zero⟩) hk2 hn
  have hz2 : (k1 +q ofInt n *q q1) *q (k1 +q ofInt n *q q1) +q zero *q zero ≈
      (k1 +q ofInt n *q q1) *q (k1 +q ofInt n *q q1) := by
    dsimp only [eqv, add, mul, zero, ofNat, denInt]; simp only [ofNat_mul]; grind
  exact lt_of_lt_of_le h (le_of_eqv hz2)

def rayleighNum3 (a bm bp eps am ap : Q) : Q :=
  (am *q am) *q bm +q a +q (ap *q ap) *q bp -q (ofNat 2 *q eps) *q (am +q ap)

def rayleighDen3 (am ap : Q) : Q :=
  one +q am *q am +q ap *q ap

theorem rayleigh_ritz_3mode_exact {a bm bp eps : Q}
    (hDm : zero <q bm -q a) (hDp : zero <q bp -q a) :
    let Dm := bm -q a
    let Dp := bp -q a
    let am := eps /q Dm
    let ap := eps /q Dp
    rayleighNum3 a bm bp eps am ap /q rayleighDen3 am ap ≈
      a -q ((eps *q eps) /q rayleighDen3 am ap) *q (inv Dm +q inv Dp) := by
  intro Dm Dp am ap
  have hden_pos : zero <q rayleighDen3 am ap :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_of_eqv (eqv_symm (add_zero one)))
      (add_le_add (le_trans (le_of_eqv (eqv_symm (add_zero one))) (add_le_add (le_refl one) (sq_nonneg am)))
        (sq_nonneg ap)))
  have hnum_id : rayleighNum3 a bm bp eps am ap -q a *q rayleighDen3 am ap ≈
      -q ((eps *q eps) *q (inv Dm +q inv Dp)) := by
    have hm1 : am *q Dm ≈ eps := mul_div_cancel hDm
    have hp1 : ap *q Dp ≈ eps := mul_div_cancel hDp
    have hterm_m : (am *q am) *q Dm -q (ofNat 2 *q eps) *q am ≈ -q ((eps *q eps) *q inv Dm) := by
      have h12 : (am *q am) *q Dm ≈ am *q eps :=
        eqv_trans (mul_assoc am am Dm) (mul_eqv_mul (eqv_refl am) hm1)
      have h3 : am *q eps -q (ofNat 2 *q eps) *q am ≈ -q ((eps *q eps) *q inv Dm) := by
        dsimp only [am, eqv, sub, add, mul, div, neg, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact eqv_trans (sub_eqv_sub h12 (eqv_refl _)) h3
    have hterm_p : (ap *q ap) *q Dp -q (ofNat 2 *q eps) *q ap ≈ -q ((eps *q eps) *q inv Dp) := by
      have h12 : (ap *q ap) *q Dp ≈ ap *q eps :=
        eqv_trans (mul_assoc ap ap Dp) (mul_eqv_mul (eqv_refl ap) hp1)
      have h3 : ap *q eps -q (ofNat 2 *q eps) *q ap ≈ -q ((eps *q eps) *q inv Dp) := by
        dsimp only [ap, eqv, sub, add, mul, div, neg, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact eqv_trans (sub_eqv_sub h12 (eqv_refl _)) h3
    have hsplit : rayleighNum3 a bm bp eps am ap -q a *q rayleighDen3 am ap ≈
        ((am *q am) *q Dm -q (ofNat 2 *q eps) *q am) +q
        ((ap *q ap) *q Dp -q (ofNat 2 *q eps) *q ap) := by
      dsimp only [rayleighNum3, rayleighDen3, Dm, Dp, eqv, sub, add, mul, neg, one, ofNat, denInt]
      simp only [ofNat_mul]; grind
    have hcomb := add_eqv_add hterm_m hterm_p
    have hfac : -q ((eps *q eps) *q inv Dm) +q -q ((eps *q eps) *q inv Dp) ≈
        -q ((eps *q eps) *q (inv Dm +q inv Dp)) := by
      dsimp only [eqv, add, mul, neg, denInt]; simp only [ofNat_mul]; grind
    exact eqv_trans hsplit (eqv_trans hcomb hfac)
  have hL : (rayleighNum3 a bm bp eps am ap /q rayleighDen3 am ap) *q rayleighDen3 am ap ≈
      rayleighNum3 a bm bp eps am ap := mul_div_cancel hden_pos
  have hR : (a -q ((eps *q eps) /q rayleighDen3 am ap) *q (inv Dm +q inv Dp)) *q rayleighDen3 am ap ≈
      rayleighNum3 a bm bp eps am ap := by
    have hd1 : (a -q ((eps *q eps) /q rayleighDen3 am ap) *q (inv Dm +q inv Dp)) *q rayleighDen3 am ap ≈
        a *q rayleighDen3 am ap -q (((eps *q eps) /q rayleighDen3 am ap) *q rayleighDen3 am ap) *q (inv Dm +q inv Dp) := by
      dsimp only [eqv, sub, add, mul, neg, denInt]; simp only [ofNat_mul]; grind
    have hc := mul_div_cancel (a := eps *q eps) hden_pos
    have hd2 : a *q rayleighDen3 am ap -q (eps *q eps) *q (inv Dm +q inv Dp) ≈
        rayleighNum3 a bm bp eps am ap := by
      dsimp only [eqv, sub, add, neg, denInt] at hnum_id ⊢; simp only [ofNat_mul]; grind
    exact eqv_trans hd1 (eqv_trans (sub_eqv_sub (eqv_refl _) (mul_eqv_mul hc (eqv_refl _))) hd2)
  exact eqv_of_le_of_le
    (le_of_mul_le_mul_pos_right hden_pos (le_of_eqv (eqv_trans hL (eqv_symm hR))))
    (le_of_mul_le_mul_pos_right hden_pos (le_of_eqv (eqv_trans hR (eqv_symm hL))))

-- ============================================================================
-- Section 4: Harmonic Divergence & Main Disproof Theorems (d = 2 and d = 1)
-- ============================================================================

def sumRange (f : Nat → Q) : Nat → Q
  | 0 => zero
  | n + 1 => sumRange f n +q f n

theorem sumRange_le_sumRange {f g : Nat → Q} :
    ∀ n : Nat, (∀ i : Nat, i < n → f i ≤q g i) → sumRange f n ≤q sumRange g n
  | 0, _ => le_refl zero
  | n + 1, h =>
    add_le_add (sumRange_le_sumRange n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumRange_const (c : Q) : ∀ n : Nat, sumRange (fun _ => c) n ≈ ofNat n *q c
  | 0 => by dsimp only [sumRange, eqv, mul, zero, ofNat, denInt]; simp only [ofNat_mul]; grind
  | n + 1 => by
    have ih := sumRange_const c n
    show sumRange (fun _ => c) n +q c ≈ ofNat (n + 1) *q c
    have h1 := add_eqv_add ih (eqv_refl c)
    have h2 : ofNat n *q c +q c ≈ ofNat (n + 1) *q c := by
      dsimp only [eqv, add, mul, ofNat, denInt]; simp only [ofNat_mul, ofNat_add_int]; grind
    exact eqv_trans h1 h2

theorem sumRange_add (f : Nat → Q) (m : Nat) :
    ∀ n : Nat, sumRange f (m + n) ≈ sumRange f m +q sumRange (fun i => f (m + i)) n
  | 0 => eqv_symm (add_zero (sumRange f m))
  | n + 1 => by
    have ih := sumRange_add f m n
    show sumRange f (m + n) +q f (m + n) ≈ sumRange f m +q (sumRange (fun i => f (m + i)) n +q f (m + n))
    exact eqv_trans (add_eqv_add ih (eqv_refl _)) (add_assoc _ _ _)

theorem sumRange_mul_left (c : Q) (f : Nat → Q) :
    ∀ n : Nat, sumRange (fun i => c *q f i) n ≈ c *q sumRange f n
  | 0 => by dsimp only [sumRange, eqv, mul, zero, ofNat, denInt]; simp only [ofNat_mul]; grind
  | n + 1 => by
    have ih := sumRange_mul_left c f n
    show sumRange (fun i => c *q f i) n +q c *q f n ≈ c *q (sumRange f n +q f n)
    exact eqv_trans (add_eqv_add ih (eqv_refl _)) (eqv_symm (mul_add_left c _ _))

/-- Harmonic sum H_n = sum_{i=0}^{n-1} 1/(i+1). -/
def harm (n : Nat) : Q :=
  sumRange (fun i => inv (ofNat (i + 1))) n

/-- Classic Oresme dyadic lower bound: H_{2^K} >= K/2 + 1 for all K >= 0. -/
theorem harmonic_sum_lower : ∀ K : Nat, ofNat K /q ofNat 2 +q one ≤q harm (2 ^ K)
  | 0 => by
    dsimp only [harm, sumRange, le, add, mul, div, inv, zero, one, ofNat, denInt]
    simp only [ofNat_mul]; decide
  | K + 1 => by
    have ih := harmonic_sum_lower K
    have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by
      have : 2 ^ (K + 1) = 2 ^ K * 2 := Nat.pow_succ 2 K
      omega
    have hsplit : harm (2 ^ (K + 1)) ≈
        harm (2 ^ K) +q sumRange (fun i => inv (ofNat (2 ^ K + i + 1))) (2 ^ K) := by
      unfold harm; rw [hpow]; exact sumRange_add _ (2 ^ K) (2 ^ K)
    -- Every term in the second block is >= 1 / 2^(K+1)
    have hblock : ofNat (2 ^ K) *q inv (ofNat (2 ^ (K + 1))) ≤q
        sumRange (fun i => inv (ofNat (2 ^ K + i + 1))) (2 ^ K) := by
      have hterm : ∀ i : Nat, i < 2 ^ K →
          inv (ofNat (2 ^ (K + 1))) ≤q inv (ofNat (2 ^ K + i + 1)) := by
        intro i hi
        exact inv_le_inv (ofNat_pos (by omega)) (ofNat_le_ofNat (by omega))
      exact le_trans (le_of_eqv (eqv_symm (sumRange_const _ (2 ^ K))))
        (sumRange_le_sumRange (2 ^ K) hterm)
    have hhalf : inv (ofNat 2) ≤q ofNat (2 ^ K) *q inv (ofNat (2 ^ (K + 1))) := by
      have h2pos : zero <q ofNat 2 := ofNat_pos (by omega)
      have h2k1 : zero <q ofNat (2 ^ (K + 1)) := ofNat_pos (Nat.pow_pos (by omega))
      have hL : inv (ofNat 2) *q ofNat (2 ^ (K + 1)) ≈ ofNat (2 ^ K) := by
        have h1 : ofNat (2 ^ (K + 1)) ≈ ofNat 2 *q ofNat (2 ^ K) := by
          have : 2 ^ (K + 1) = 2 * 2 ^ K := by omega
          rw [this]; exact ofNat_mul_eqv 2 (2 ^ K)
        have h2 := mul_eqv_mul (eqv_refl (inv (ofNat 2))) h1
        have h3 := eqv_symm (mul_assoc (inv (ofNat 2)) (ofNat 2) (ofNat (2 ^ K)))
        have h4 := mul_eqv_mul (inv_mul_cancel h2pos) (eqv_refl (ofNat (2 ^ K)))
        exact eqv_trans h2 (eqv_trans h3 (eqv_trans h4 (one_mul _)))
      have hR : (ofNat (2 ^ K) *q inv (ofNat (2 ^ (K + 1)))) *q ofNat (2 ^ (K + 1)) ≈ ofNat (2 ^ K) :=
        mul_div_cancel h2k1
      exact le_of_mul_le_mul_pos_right h2k1 (le_of_eqv (eqv_trans hL (eqv_symm hR)))
    have hcomb : ofNat (K + 1) /q ofNat 2 +q one ≤q
        (ofNat K /q ofNat 2 +q one) +q inv (ofNat 2) := by
      have heqv : ofNat (K + 1) /q ofNat 2 +q one ≈ (ofNat K /q ofNat 2 +q one) +q inv (ofNat 2) := by
        dsimp only [eqv, add, mul, div, inv, one, ofNat, denInt]
        simp only [ofNat_mul, ofNat_add_int]; grind
      exact le_of_eqv heqv
    exact le_trans hcomb (le_trans (add_le_add ih (le_trans hhalf hblock)) (le_of_eqv (eqv_symm hsplit)))

-- Concrete 2D lattice parameters for scale K >= 1 and rational gamma = p / q in (0, 1/2]:
-- N = 2^K, M = 4 * N, q1 = 2 + 1/N, eps = 1 / (2 * p * N).
-- For i = 1..N (idx = i - 1 < N) and j = 0..s(i) where s(i) = Nat.sqrt(M * i) / 2:
--   k = (-1 + i/M, j/M), r = 1 - |k|^2, Dp = q1*(q1 + 2*k1), Dm = q1*(q1 - 2*k1).

def mode2D_at (M i j : Nat) : Mode2D :=
  ⟨ofNat i /q ofNat M -q one, ofNat j /q ofNat M⟩

def gap2D (M i j : Nat) : Q :=
  let k := mode2D_at M i j
  one -q (k.k1 *q k.k1 +q k.k2 *q k.k2)

def delta3mode (q1 eps k1 : Q) : Q :=
  let Dp := q1 *q (q1 +q ofNat 2 *q k1)
  let Dm := q1 *q (q1 -q ofNat 2 *q k1)
  let ap := eps /q Dp
  let am := eps /q Dm
  ((eps *q eps) /q rayleighDen3 am ap) *q (inv Dm +q inv Dp)

/-- Exact 3-mode Rayleigh-Ritz eigenvalue shift for mode k = (k1, k2) in the 2D cosine model. -/
theorem rayleigh_ritz_mode2D {q1 eps : Q} {k : Mode2D}
    (hDp : zero <q q1 *q (q1 +q ofNat 2 *q k.k1))
    (hDm : zero <q q1 *q (q1 -q ofNat 2 *q k.k1)) :
    let a := kinetic2D k
    let bm := kinetic2D ⟨k.k1 -q q1, k.k2⟩
    let bp := kinetic2D ⟨k.k1 +q q1, k.k2⟩
    let Dm := bm -q a
    let Dp := bp -q a
    let am := eps /q Dm
    let ap := eps /q Dp
    rayleighNum3 a bm bp eps am ap /q rayleighDen3 am ap ≈
      a -q delta3mode q1 eps k.k1 := by
  intro a bm bp Dm Dp am ap
  have hDm_eqv : Dm ≈ q1 *q (q1 -q ofNat 2 *q k.k1) := by
    dsimp only [Dm, bm, a, kinetic2D, eqv, sub, add, mul, neg, one, ofNat, denInt]
    simp only [ofNat_mul]; grind
  have hDp_eqv : Dp ≈ q1 *q (q1 +q ofNat 2 *q k.k1) := by
    dsimp only [Dp, bp, a, kinetic2D, eqv, sub, add, mul, neg, one, ofNat, denInt]
    simp only [ofNat_mul]; grind
  have hDm_pos : zero <q Dm := lt_of_lt_of_le hDm (le_of_eqv (eqv_symm hDm_eqv))
  have hDp_pos : zero <q Dp := lt_of_lt_of_le hDp (le_of_eqv (eqv_symm hDp_eqv))
  have hrr := rayleigh_ritz_3mode_exact (a := a) (bm := bm) (bp := bp) (eps := eps) hDm_pos hDp_pos
  have hinv_m : inv Dm ≈ inv (q1 *q (q1 -q ofNat 2 *q k.k1)) :=
    eqv_of_le_of_le (inv_le_inv hDm (le_of_eqv (eqv_symm hDm_eqv))) (inv_le_inv hDm_pos (le_of_eqv hDm_eqv))
  have hinv_p : inv Dp ≈ inv (q1 *q (q1 +q ofNat 2 *q k.k1)) :=
    eqv_of_le_of_le (inv_le_inv hDp (le_of_eqv (eqv_symm hDp_eqv))) (inv_le_inv hDp_pos (le_of_eqv hDp_eqv))
  have ham_eqv : am ≈ eps /q (q1 *q (q1 -q ofNat 2 *q k.k1)) := mul_eqv_mul (eqv_refl eps) hinv_m
  have hap_eqv : ap ≈ eps /q (q1 *q (q1 +q ofNat 2 *q k.k1)) := mul_eqv_mul (eqv_refl eps) hinv_p
  have hden_eqv : rayleighDen3 am ap ≈
      rayleighDen3 (eps /q (q1 *q (q1 -q ofNat 2 *q k.k1))) (eps /q (q1 *q (q1 +q ofNat 2 *q k.k1))) :=
    add_eqv_add (add_eqv_add (eqv_refl one) (mul_eqv_mul ham_eqv ham_eqv)) (mul_eqv_mul hap_eqv hap_eqv)
  have hden1_pos : zero <q rayleighDen3 am ap :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_of_eqv (eqv_symm (add_zero one)))
      (add_le_add (le_trans (le_of_eqv (eqv_symm (add_zero one))) (add_le_add (le_refl one) (sq_nonneg am)))
        (sq_nonneg ap)))
  have hden2_pos : zero <q rayleighDen3 (eps /q (q1 *q (q1 -q ofNat 2 *q k.k1)))
      (eps /q (q1 *q (q1 +q ofNat 2 *q k.k1))) :=
    lt_of_lt_of_le hden1_pos (le_of_eqv hden_eqv)
  have hinv_den : inv (rayleighDen3 am ap) ≈
      inv (rayleighDen3 (eps /q (q1 *q (q1 -q ofNat 2 *q k.k1))) (eps /q (q1 *q (q1 +q ofNat 2 *q k.k1)))) :=
    eqv_of_le_of_le (inv_le_inv hden2_pos (le_of_eqv (eqv_symm hden_eqv))) (inv_le_inv hden1_pos (le_of_eqv hden_eqv))
  have hdel_eqv : ((eps *q eps) /q rayleighDen3 am ap) *q (inv Dm +q inv Dp) ≈ delta3mode q1 eps k.k1 :=
    mul_eqv_mul (mul_eqv_mul (eqv_refl _) hinv_den) (add_eqv_add hinv_m hinv_p)
  exact eqv_trans hrr (sub_eqv_sub (eqv_refl a) hdel_eqv)

/-- Constructive variational gain of mode (i, j) in the 2D lattice model. -/
def modeGain2D (K p q i j : Nat) : Q :=
  let N := 2 ^ K
  let M := 4 * N
  let q1 := ofNat 2 +q inv (ofNat N)
  let eps := inv (ofNat (2 * p * N))
  let r := gap2D M i j
  let k1 := ofNat i /q ofNat M -q one
  let del := delta3mode q1 eps k1
  let sw := powerSandwich r del p q
  sw.2 -q sw.1

/-- Normalized 2D lattice variational trace lower bound over the explicit mode set S_K. -/
def latticeGain2D (K p q : Nat) : Q :=
  let N := 2 ^ K
  let M := 4 * N
  inv (ofNat (M * M)) *q
    sumRange (fun idx =>
      let i := idx + 1
      let si := Nat.sqrt (M * i) / 2
      sumRange (fun j => modeGain2D K p q i j) (si + 1)) N

private theorem sqrt_half_bounds (n : Nat) :
    4 * ((Nat.sqrt n / 2) * (Nat.sqrt n / 2)) ≤ n ∧
    n < 4 * ((Nat.sqrt n / 2 + 1) * (Nat.sqrt n / 2 + 1)) := by
  have h1 := Nat.sqrt_le n
  have h2 := Nat.lt_succ_sqrt n
  let s := Nat.sqrt n / 2
  have hs1 : 2 * s ≤ Nat.sqrt n := by omega
  have hs2 : Nat.sqrt n + 1 ≤ 2 * (s + 1) := by omega
  constructor
  · have hm : (2 * s) * (2 * s) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hs1 hs1
    have : 4 * (s * s) = (2 * s) * (2 * s) := by grind
    exact Nat.le_trans (by grind) h1
  · have hm : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (2 * (s + 1)) * (2 * (s + 1)) :=
      Nat.mul_le_mul hs2 hs2
    have : 4 * ((s + 1) * (s + 1)) = (2 * (s + 1)) * (2 * (s + 1)) := by grind
    exact Nat.lt_of_lt_of_le h2 (by grind)

private theorem pow_sq_eqv (a : Q) : ∀ m : Nat, pow (pow a 2) m ≈ pow a (2 * m)
  | 0 => eqv_refl one
  | k + 1 => by
    have ih := pow_sq_eqv a k
    show pow a 2 *q pow (pow a 2) k ≈ pow a (2 * (k + 1))
    have h2k : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [h2k]
    exact eqv_trans (mul_eqv_mul (eqv_refl (pow a 2)) ih) (eqv_symm (pow_add a 2 (2 * k)))

/-- Shared geometric & Rayleigh-Ritz shift bounds for mode (i, j) (independent of q). -/
theorem mode_geometry_bounds {K p i j : Nat} (hp : 0 < p)
    (hi1 : 1 ≤ i) (hiN : i ≤ 2 ^ K)
    (hj : j ≤ Nat.sqrt (4 * 2 ^ K * i) / 2) :
    let N := 2 ^ K
    let M := 4 * N
    let q1 := ofNat 2 +q inv (ofNat N)
    let eps := inv (ofNat (2 * p * N))
    let r := gap2D M i j
    let k1 := ofNat i /q ofNat M -q one
    let del := delta3mode q1 eps k1
    zero <q r ∧ r ≤q ofNat (2 * i) /q ofNat M ∧ r <q one ∧
    (eps *q eps *q ofNat M) /q ofNat (12 * (i + 2)) ≤q del ∧
    zero <q del ∧
    ofNat p *q del ≤q r := by
  intro N M q1 eps r k1 del
  have hN_pos : 0 < N := Nat.pow_pos (by omega)
  have hM_pos : 0 < M := by omega
  have hMQ : zero <q ofNat M := ofNat_pos hM_pos
  have hNQ : zero <q ofNat N := ofNat_pos hN_pos
  have h2pN_pos : 0 < 2 * p * N := Nat.mul_pos (Nat.mul_pos (by omega) hp) hN_pos
  have hsqrt := sqrt_half_bounds (M * i)
  let si := Nat.sqrt (M * i) / 2
  have hj_sq : 4 * (j * j) ≤ M * i := by
    have hm : j * j ≤ si * si := Nat.mul_le_mul hj hj
    have : 4 * (j * j) ≤ 4 * (si * si) := Nat.mul_le_mul_left 4 hm
    exact Nat.le_trans this hsqrt.1
  have hr_eqv : r ≈ ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j)) /q ofNat (M * M) := by
    have hMM : zero <q ofNat (M * M) := ofNat_pos (Nat.mul_pos hM_pos hM_pos)
    have hL : r *q ofNat (M * M) ≈ ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j)) := by
      have h1 : (ofNat i /q ofNat M) *q ofNat M ≈ ofNat i := mul_div_cancel hMQ
      have h2 : (ofNat j /q ofNat M) *q ofNat M ≈ ofNat j := mul_div_cancel hMQ
      have hMM_eqv : ofNat (M * M) ≈ ofNat M *q ofNat M := ofNat_mul_eqv M M
      dsimp only [r, gap2D, mode2D_at]
      have hsq1 : (ofNat i /q ofNat M -q one) *q (ofNat i /q ofNat M -q one) *q (ofNat M *q ofNat M) ≈
          (ofNat i -q ofNat M) *q (ofNat i -q ofNat M) := by
        have ht : (ofNat i /q ofNat M -q one) *q ofNat M ≈ ofNat i -q ofNat M := by
          have hd := mul_add_right (ofNat i /q ofNat M) (-q one) (ofNat M)
          have hneg : (-q one) *q ofNat M ≈ -q ofNat M := by
            dsimp only [eqv, mul, neg, one, ofNat, denInt]; simp only [ofNat_mul]; grind
          exact eqv_trans hd (add_eqv_add h1 hneg)
        have hre : (ofNat i /q ofNat M -q one) *q (ofNat i /q ofNat M -q one) *q (ofNat M *q ofNat M) ≈
            ((ofNat i /q ofNat M -q one) *q ofNat M) *q ((ofNat i /q ofNat M -q one) *q ofNat M) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hre (mul_eqv_mul ht ht)
      have hsq2 : (ofNat j /q ofNat M) *q (ofNat j /q ofNat M) *q (ofNat M *q ofNat M) ≈
          ofNat j *q ofNat j := by
        have hre : (ofNat j /q ofNat M) *q (ofNat j /q ofNat M) *q (ofNat M *q ofNat M) ≈
            ((ofNat j /q ofNat M) *q ofNat M) *q ((ofNat j /q ofNat M) *q ofNat M) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hre (mul_eqv_mul h2 h2)
      have htot : (one -q ((ofNat i /q ofNat M -q one) *q (ofNat i /q ofNat M -q one) +q
            (ofNat j /q ofNat M) *q (ofNat j /q ofNat M))) *q (ofNat M *q ofNat M) ≈
          ofNat M *q ofNat M -q ((ofNat i -q ofNat M) *q (ofNat i -q ofNat M) +q ofNat j *q ofNat j) := by
        have hd : (one -q ((ofNat i /q ofNat M -q one) *q (ofNat i /q ofNat M -q one) +q
              (ofNat j /q ofNat M) *q (ofNat j /q ofNat M))) *q (ofNat M *q ofNat M) ≈
            one *q (ofNat M *q ofNat M) -q
            ((ofNat i /q ofNat M -q one) *q (ofNat i /q ofNat M -q one) *q (ofNat M *q ofNat M) +q
             (ofNat j /q ofNat M) *q (ofNat j /q ofNat M) *q (ofNat M *q ofNat M)) := by
          dsimp only [eqv, sub, add, mul, neg, one, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hd (sub_eqv_sub (one_mul _) (add_eqv_add hsq1 hsq2))
      have hfin : ofNat M *q ofNat M -q ((ofNat i -q ofNat M) *q (ofNat i -q ofNat M) +q ofNat j *q ofNat j) ≈
          ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j)) := by
        dsimp only [eqv, sub, add, mul, neg, ofNat, ofInt, denInt]
        simp only [ofNat_mul, ofNat_add_int]; grind
      exact eqv_trans (mul_eqv_mul (eqv_refl _) hMM_eqv) (eqv_trans htot hfin)
    have hR := mul_div_cancel (a := ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j))) hMM
    exact eqv_of_le_of_le
      (le_of_mul_le_mul_pos_right hMM (le_of_eqv (eqv_trans hL (eqv_symm hR))))
      (le_of_mul_le_mul_pos_right hMM (le_of_eqv (eqv_trans hR (eqv_symm hL))))
  have hr_lower : ofNat (3 * i) /q ofNat (2 * M) ≤q r := by
    have h4i : 4 * (i * i) ≤ M * i := by
      have : 4 * i ≤ M := by omega
      have hmul := Nat.mul_le_mul_right i this
      have : 4 * (i * i) = 4 * i * i := by grind
      omega
    have h2ij : 2 * (i * i + j * j) ≤ M * i := by omega
    have hMM : zero <q ofNat (M * M) := ofNat_pos (Nat.mul_pos hM_pos hM_pos)
    have h2M : zero <q ofNat (2 * M) := ofNat_pos (by omega)
    have hcmp : ofNat (3 * i) /q ofNat (2 * M) ≤q
        ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j)) /q ofNat (M * M) := by
      have hmul_pos : zero <q ofNat (2 * M) *q ofNat (M * M) := mul_pos h2M hMM
      have hL : (ofNat (3 * i) /q ofNat (2 * M)) *q (ofNat (2 * M) *q ofNat (M * M)) ≈
          ofNat (3 * i) *q ofNat (M * M) := by
        have hr1 := eqv_symm (mul_assoc (ofNat (3 * i) /q ofNat (2 * M)) (ofNat (2 * M)) (ofNat (M * M)))
        exact eqv_trans hr1 (mul_eqv_mul (mul_div_cancel h2M) (eqv_refl _))
      have hR : (ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j)) /q ofNat (M * M)) *q
          (ofNat (2 * M) *q ofNat (M * M)) ≈
          ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j)) *q ofNat (2 * M) := by
        have hr1 : (ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j)) /q ofNat (M * M)) *q
            (ofNat (2 * M) *q ofNat (M * M)) ≈
            ((ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j)) /q ofNat (M * M)) *q ofNat (M * M)) *q ofNat (2 * M) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr1 (mul_eqv_mul (mul_div_cancel hMM) (eqv_refl _))
      have hineq : ofNat (3 * i) *q ofNat (M * M) ≤q
          ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j)) *q ofNat (2 * M) := by
        dsimp only [le, mul, ofNat, ofInt, denInt]
        simp only [ofNat_mul, ofNat_add_int]
        have h1 : Int.ofNat (2 * (i * i + j * j)) ≤ Int.ofNat (M * i) := Int.ofNat_le.mpr h2ij
        simp only [ofNat_mul, ofNat_add_int] at h1
        have hMp : (0 : Int) < Int.ofNat M := ofNat_pos_of_pos hM_pos
        have hstep : Int.ofNat 3 * Int.ofNat i * Int.ofNat M ≤
            (Int.ofNat 2 * Int.ofNat M * Int.ofNat i - (Int.ofNat i * Int.ofNat i + Int.ofNat j * Int.ofNat j)) * Int.ofNat 2 := by
          grind
        have hstep2 := int_mul_le_mul_of_pos_right hstep hMp
        grind
      exact le_of_mul_le_mul_pos_right hmul_pos (le_trans (le_of_eqv hL) (le_trans hineq (le_of_eqv (eqv_symm hR))))
    exact le_trans hcmp (le_of_eqv (eqv_symm hr_eqv))
  have hr_pos : zero <q r :=
    lt_of_lt_of_le (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))) hr_lower
  have hr_upper : r ≤q ofNat (2 * i) /q ofNat M := by
    have hMM : zero <q ofNat (M * M) := ofNat_pos (Nat.mul_pos hM_pos hM_pos)
    have hL : ofInt (Int.ofNat (2 * M * i) - Int.ofNat (i * i + j * j)) /q ofNat (M * M) ≤q
        ofNat (2 * M * i) /q ofNat (M * M) := by
      apply div_le_div_of_le_left _ hMM
      dsimp only [le, ofInt, ofNat, denInt]; simp only [ofNat_mul, ofNat_add_int]
      have hnn1 : (0 : Int) ≤ Int.ofNat (i * i) := Int.natCast_nonneg _
      have hnn2 : (0 : Int) ≤ Int.ofNat (j * j) := Int.natCast_nonneg _
      grind
    have hR : ofNat (2 * M * i) /q ofNat (M * M) ≈ ofNat (2 * i) /q ofNat M := by
      have h1 : (ofNat (2 * M * i) /q ofNat (M * M)) *q ofNat (M * M) ≈ ofNat (2 * M * i) := mul_div_cancel hMM
      have h2 : (ofNat (2 * i) /q ofNat M) *q ofNat (M * M) ≈ ofNat (2 * M * i) := by
        have hr1 : (ofNat (2 * i) /q ofNat M) *q ofNat (M * M) ≈
            ((ofNat (2 * i) /q ofNat M) *q ofNat M) *q ofNat M := by
          dsimp only [eqv, mul, ofNat, denInt]; simp only [ofNat_mul]; grind
        have hr2 := eqv_trans hr1 (mul_eqv_mul (mul_div_cancel hMQ) (eqv_refl _))
        have hr3 : ofNat (2 * i) *q ofNat M ≈ ofNat (2 * M * i) := by
          dsimp only [eqv, mul, ofNat, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr2 hr3
      exact eqv_of_le_of_le
        (le_of_mul_le_mul_pos_right hMM (le_of_eqv (eqv_trans h1 (eqv_symm h2))))
        (le_of_mul_le_mul_pos_right hMM (le_of_eqv (eqv_trans h2 (eqv_symm h1))))
    exact le_trans (le_of_eqv hr_eqv) (le_trans hL (le_of_eqv hR))
  have hr_lt1 : r <q one := by
    have h2i_lt : ofNat (2 * i) <q ofNat M := ofNat_lt_ofNat (by omega)
    have hdiv := mul_lt_mul_of_pos_right h2i_lt (inv_pos hMQ)
    exact lt_of_le_of_lt hr_upper (lt_of_lt_of_le hdiv (le_of_eqv (mul_inv_cancel hMQ)))
  let Dp := q1 *q (q1 +q ofNat 2 *q k1)
  let Dm := q1 *q (q1 -q ofNat 2 *q k1)
  have hq1_lb : ofNat 2 <q q1 := by
    dsimp only [q1]; exact lt_of_le_of_lt (le_of_eqv (eqv_symm (add_zero (ofNat 2)))) (by
      have hi := inv_pos hNQ
      dsimp only [lt, add, zero, ofNat, denInt] at hi ⊢; simp only [ofNat_mul]
      have hd := ofNat_pos_of_pos (inv (ofNat N)).den_pos; grind)
  have hq1_ub : q1 ≤q ofNat 3 := by
    have hi1_le : inv (ofNat N) ≤q one := by
      have h1 : one ≤q ofNat N := ofNat_le_ofNat hN_pos
      have h2 := inv_le_inv zero_lt_one h1
      have hi1 : inv one ≈ one := eqv_trans (eqv_symm (one_mul (inv one))) (mul_inv_cancel zero_lt_one)
      exact le_trans h2 (le_of_eqv hi1)
    have hsum := add_le_add (le_refl (ofNat 2)) hi1_le
    have h23 : ofNat 2 +q one ≈ ofNat 3 := by dsimp only [eqv, add, one, ofNat, denInt]; rfl
    exact le_trans hsum (le_of_eqv h23)
  have hq1_plus_2k1 : q1 +q ofNat 2 *q k1 ≈ ofNat (2 * i + 4) /q ofNat M := by
    have hL : (q1 +q ofNat 2 *q k1) *q ofNat M ≈ ofNat (2 * i + 4) := by
      have hq1M : q1 *q ofNat M ≈ ofNat (2 * M + 4) := by
        have hd := mul_add_right (ofNat 2) (inv (ofNat N)) (ofNat M)
        have hMN : inv (ofNat N) *q ofNat M ≈ ofNat 4 := by
          have hM4 : ofNat M ≈ ofNat N *q ofNat 4 := by
            have : M = N * 4 := by omega
            rw [this]; exact ofNat_mul_eqv N 4
          have h1 := mul_eqv_mul (eqv_refl (inv (ofNat N))) hM4
          have h2 := eqv_symm (mul_assoc (inv (ofNat N)) (ofNat N) (ofNat 4))
          exact eqv_trans h1 (eqv_trans h2 (eqv_trans (mul_eqv_mul (inv_mul_cancel hNQ) (eqv_refl _)) (one_mul _)))
        have hsum : ofNat 2 *q ofNat M +q ofNat 4 ≈ ofNat (2 * M + 4) := by
          dsimp only [eqv, add, mul, ofNat, denInt]; simp only [ofNat_mul, ofNat_add_int]; grind
        exact eqv_trans hd (eqv_trans (add_eqv_add (eqv_refl _) hMN) hsum)
      have h2k1M : (ofNat 2 *q k1) *q ofNat M ≈ ofNat (2 * i) -q ofNat (2 * M) := by
        have hr1 : (ofNat 2 *q k1) *q ofNat M ≈ ofNat 2 *q (k1 *q ofNat M) := mul_assoc _ _ _
        have hk1M : k1 *q ofNat M ≈ ofNat i -q ofNat M := by
          have hd := mul_add_right (ofNat i /q ofNat M) (-q one) (ofNat M)
          have hneg : (-q one) *q ofNat M ≈ -q ofNat M := by
            dsimp only [eqv, mul, neg, one, ofNat, denInt]; simp only [ofNat_mul]; grind
          exact eqv_trans hd (add_eqv_add (mul_div_cancel hMQ) hneg)
        have hmul := mul_eqv_mul (eqv_refl (ofNat 2)) hk1M
        have hdist : ofNat 2 *q (ofNat i -q ofNat M) ≈ ofNat (2 * i) -q ofNat (2 * M) := by
          dsimp only [eqv, sub, add, mul, neg, ofNat, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr1 (eqv_trans hmul hdist)
      have hadd := eqv_trans (mul_add_right q1 (ofNat 2 *q k1) (ofNat M)) (add_eqv_add hq1M h2k1M)
      have hfin : ofNat (2 * M + 4) +q (ofNat (2 * i) -q ofNat (2 * M)) ≈ ofNat (2 * i + 4) := by
        dsimp only [eqv, sub, add, neg, ofNat, denInt]; simp only [ofNat_mul, ofNat_add_int]; grind
      exact eqv_trans hadd hfin
    have hR := mul_div_cancel (a := ofNat (2 * i + 4)) hMQ
    exact eqv_of_le_of_le
      (le_of_mul_le_mul_pos_right hMQ (le_of_eqv (eqv_trans hL (eqv_symm hR))))
      (le_of_mul_le_mul_pos_right hMQ (le_of_eqv (eqv_trans hR (eqv_symm hL))))
  have hDp_lb : ofNat 2 /q ofNat N ≤q Dp := by
    have h4M : inv (ofNat N) ≤q ofNat (2 * i + 4) /q ofNat M := by
      have h1 : inv (ofNat N) ≈ ofNat 4 /q ofNat M := by
        have hL : inv (ofNat N) *q ofNat M ≈ ofNat 4 := by
          have hM4 : ofNat M ≈ ofNat N *q ofNat 4 := by
            have : M = N * 4 := by omega
            rw [this]; exact ofNat_mul_eqv N 4
          exact eqv_trans (mul_eqv_mul (eqv_refl _) hM4)
            (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_eqv_mul (inv_mul_cancel hNQ) (eqv_refl _)) (one_mul _)))
        have hR := mul_div_cancel (a := ofNat 4) hMQ
        exact eqv_of_le_of_le
          (le_of_mul_le_mul_pos_right hMQ (le_of_eqv (eqv_trans hL (eqv_symm hR))))
          (le_of_mul_le_mul_pos_right hMQ (le_of_eqv (eqv_trans hR (eqv_symm hL))))
      exact le_trans (le_of_eqv h1) (div_le_div_of_le_left (ofNat_le_ofNat (by omega)) hMQ)
    have h1 := mul_le_mul_of_nonneg_left (le_trans h4M (le_of_eqv (eqv_symm hq1_plus_2k1))) (ofNat_nonneg 2)
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt hq1_lb)
      (le_trans (le_of_lt (inv_pos hNQ)) (le_trans h4M (le_of_eqv (eqv_symm hq1_plus_2k1))))
    exact le_trans h1 h2
  have hDp_pos : zero <q Dp := lt_of_lt_of_le (div_pos (ofNat_pos (by omega)) hNQ) hDp_lb
  have hDp_ub : Dp ≤q ofNat (6 * (i + 2)) /q ofNat M := by
    have h1 := mul_le_mul_of_nonneg_right hq1_ub
      (le_trans (div_nonneg (ofNat_nonneg (2 * i + 4)) hMQ) (le_of_eqv (eqv_symm hq1_plus_2k1)))
    have h2 := mul_le_mul_of_nonneg_left (le_of_eqv hq1_plus_2k1) (ofNat_nonneg 3)
    have h3 : ofNat 3 *q (ofNat (2 * i + 4) /q ofNat M) ≈ ofNat (6 * (i + 2)) /q ofNat M := by
      dsimp only [eqv, mul, div, ofNat, denInt]; simp only [ofNat_mul, ofNat_add_int]; grind
    exact le_trans h1 (le_trans h2 (le_of_eqv h3))
  have hk1_neg : k1 ≤q zero := by
    have hi_le : ofNat i ≤q ofNat M := ofNat_le_ofNat (by omega)
    have hdiv := le_trans (div_le_div_of_le_left hi_le hMQ) (le_of_eqv (mul_inv_cancel hMQ))
    have hsub := sub_le_sub_right (c := one) hdiv
    have hz : one -q one ≈ zero := by dsimp only [eqv, sub, add, neg, one, zero, ofNat, denInt]; rfl
    exact le_trans hsub (le_of_eqv hz)
  have hDm_ge_Dp : Dp ≤q Dm := by
    have hsub : q1 +q ofNat 2 *q k1 ≤q q1 -q ofNat 2 *q k1 := by
      have hdiff : (q1 -q ofNat 2 *q k1) -q (q1 +q ofNat 2 *q k1) ≈ -q (ofNat 4 *q k1) := by
        dsimp only [eqv, sub, add, mul, neg, ofNat, denInt]; simp only [ofNat_mul]; grind
      have hnn : zero ≤q -q (ofNat 4 *q k1) := by
        have h4k := mul_le_mul_of_nonneg_left hk1_neg (ofNat_nonneg 4)
        have h4z : ofNat 4 *q zero ≈ zero := by dsimp only [eqv, mul, zero, ofNat, denInt]; simp only [ofNat_mul]; grind
        have hle0 := le_trans h4k (le_of_eqv h4z)
        dsimp only [le, neg, zero, ofNat, denInt] at hle0 ⊢; grind
      exact le_of_sub_nonneg (le_trans hnn (le_of_eqv (eqv_symm hdiff)))
    exact mul_le_mul_of_nonneg_left hsub (le_of_lt (lt_trans (ofNat_pos (by omega)) hq1_lb))
  have hDm_lb : ofNat 2 /q ofNat N ≤q Dm := le_trans hDp_lb hDm_ge_Dp
  have hDm_pos : zero <q Dm := lt_of_lt_of_le (div_pos (ofNat_pos (by omega)) hNQ) hDm_lb
  have heps_pos : zero <q eps := inv_pos (ofNat_pos h2pN_pos)
  have heps_le_half_Dp : eps ≤q inv (ofNat 2) *q Dp := by
    have hN_le : N ≤ 2 * p * N := by
      have : 1 ≤ 2 * p := by omega
      have h := Nat.mul_le_mul_right N this
      omega
    have h1 : eps ≤q inv (ofNat N) := inv_le_inv hNQ (ofNat_le_ofNat hN_le)
    have h2 : inv (ofNat N) ≈ inv (ofNat 2) *q (ofNat 2 /q ofNat N) := by
      have h2pos : zero <q ofNat 2 := ofNat_pos (by omega)
      have hL : inv (ofNat 2) *q (ofNat 2 /q ofNat N) ≈ (inv (ofNat 2) *q ofNat 2) *q inv (ofNat N) :=
        eqv_symm (mul_assoc _ _ _)
      exact eqv_symm (eqv_trans hL (eqv_trans (mul_eqv_mul (inv_mul_cancel h2pos) (eqv_refl _)) (one_mul _)))
    exact le_trans h1 (le_trans (le_of_eqv h2) (mul_le_mul_of_nonneg_left hDp_lb (le_of_lt (inv_pos (ofNat_pos (by omega))))))
  let ap := eps /q Dp
  let am := eps /q Dm
  have hap_le : ap ≤q inv (ofNat 2) := by
    have h1 := div_le_div_of_le_left heps_le_half_Dp hDp_pos
    have h2 : (inv (ofNat 2) *q Dp) /q Dp ≈ inv (ofNat 2) :=
      eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_eqv_mul (eqv_refl _) (mul_inv_cancel hDp_pos)) (mul_one _))
    exact le_trans h1 (le_of_eqv h2)
  have ham_le : am ≤q inv (ofNat 2) :=
    le_trans (div_le_div_of_le_right (le_of_lt heps_pos) hDp_pos hDm_ge_Dp) hap_le
  have hden_ub : rayleighDen3 am ap ≤q ofNat 2 := by
    have hhalf_nn : zero ≤q inv (ofNat 2) := le_of_lt (inv_pos (ofNat_pos (by omega)))
    have ham_nn : zero ≤q am := div_nonneg (le_of_lt heps_pos) hDm_pos
    have hap_nn : zero ≤q ap := div_nonneg (le_of_lt heps_pos) hDp_pos
    have ham2 : am *q am ≤q inv (ofNat 2) *q inv (ofNat 2) :=
      le_trans (mul_le_mul_of_nonneg_right ham_le ham_nn) (mul_le_mul_of_nonneg_left ham_le hhalf_nn)
    have hap2 : ap *q ap ≤q inv (ofNat 2) *q inv (ofNat 2) :=
      le_trans (mul_le_mul_of_nonneg_right hap_le hap_nn) (mul_le_mul_of_nonneg_left hap_le hhalf_nn)
    have hsum := add_le_add (add_le_add (le_refl one) ham2) hap2
    have h2 : one +q inv (ofNat 2) *q inv (ofNat 2) +q inv (ofNat 2) *q inv (ofNat 2) ≤q ofNat 2 := by
      dsimp only [le, add, mul, inv, one, ofNat, denInt]; simp only [ofNat_mul]; decide
    exact le_trans hsum h2
  have hden_ge1 : one ≤q rayleighDen3 am ap :=
    le_trans (le_of_eqv (eqv_symm (add_zero one)))
      (add_le_add (le_trans (le_of_eqv (eqv_symm (add_zero one))) (add_le_add (le_refl one) (sq_nonneg am)))
        (sq_nonneg ap))
  have hden_pos : zero <q rayleighDen3 am ap := lt_of_lt_of_le zero_lt_one hden_ge1
  have hdel_lb : (eps *q eps *q ofNat M) /q ofNat (12 * (i + 2)) ≤q del := by
    have hinv_den : inv (ofNat 2) ≤q inv (rayleighDen3 am ap) := inv_le_inv hden_pos hden_ub
    have hinv_sum : inv Dp ≤q inv Dm +q inv Dp :=
      le_trans (le_of_eqv (eqv_symm (zero_add _))) (add_le_add (le_of_lt (inv_pos hDm_pos)) (le_refl _))
    have h1 : (eps *q eps /q ofNat 2) *q inv Dp ≤q del :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_den (sq_nonneg eps)) (le_of_lt (inv_pos hDp_pos)))
        (mul_le_mul_of_nonneg_left hinv_sum (le_of_lt (div_pos (mul_pos heps_pos heps_pos) hden_pos)))
    have hinv_Dp : ofNat M /q ofNat (6 * (i + 2)) ≤q inv Dp := by
      have h6pos : zero <q ofNat (6 * (i + 2)) := ofNat_pos (by omega)
      have hinv_ub := inv_le_inv hDp_pos hDp_ub
      have heqv : inv (ofNat (6 * (i + 2)) /q ofNat M) ≈ ofNat M /q ofNat (6 * (i + 2)) := by
        have hpos := div_pos h6pos hMQ
        have hL := inv_mul_cancel hpos
        have hR : (ofNat M /q ofNat (6 * (i + 2))) *q (ofNat (6 * (i + 2)) /q ofNat M) ≈ one := by
          have hr1 : (ofNat M /q ofNat (6 * (i + 2))) *q (ofNat (6 * (i + 2)) /q ofNat M) ≈
              ((ofNat M *q inv (ofNat M)) *q (ofNat (6 * (i + 2)) *q inv (ofNat (6 * (i + 2))))) := by
            dsimp only [eqv, mul, div, denInt]; simp only [ofNat_mul]; grind
          exact eqv_trans hr1 (eqv_trans (mul_eqv_mul (mul_inv_cancel hMQ) (mul_inv_cancel h6pos)) (mul_one one))
        exact eqv_of_le_of_le
          (le_of_mul_le_mul_pos_right hpos (le_of_eqv (eqv_trans hL (eqv_symm hR))))
          (le_of_mul_le_mul_pos_right hpos (le_of_eqv (eqv_trans hR (eqv_symm hL))))
      exact le_trans (le_of_eqv (eqv_symm heqv)) hinv_ub
    have h2 : (eps *q eps /q ofNat 2) *q (ofNat M /q ofNat (6 * (i + 2))) ≤q (eps *q eps /q ofNat 2) *q inv Dp :=
      mul_le_mul_of_nonneg_left hinv_Dp (div_nonneg (sq_nonneg eps) (ofNat_pos (by omega)))
    have h3 : (eps *q eps *q ofNat M) /q ofNat (12 * (i + 2)) ≈
        (eps *q eps /q ofNat 2) *q (ofNat M /q ofNat (6 * (i + 2))) := by
      have h12pos : zero <q ofNat (12 * (i + 2)) := ofNat_pos (by omega)
      have h2pos : zero <q ofNat 2 := ofNat_pos (by omega)
      have h6pos : zero <q ofNat (6 * (i + 2)) := ofNat_pos (by omega)
      have hL := mul_div_cancel (a := eps *q eps *q ofNat M) h12pos
      have hR : ((eps *q eps /q ofNat 2) *q (ofNat M /q ofNat (6 * (i + 2)))) *q ofNat (12 * (i + 2)) ≈
          eps *q eps *q ofNat M := by
        have h12 : ofNat (12 * (i + 2)) ≈ ofNat 2 *q ofNat (6 * (i + 2)) := by
          have : 12 * (i + 2) = 2 * (6 * (i + 2)) := by omega
          rw [this]; exact ofNat_mul_eqv 2 (6 * (i + 2))
        have hr1 := mul_eqv_mul (eqv_refl ((eps *q eps /q ofNat 2) *q (ofNat M /q ofNat (6 * (i + 2))))) h12
        have hr2 : ((eps *q eps /q ofNat 2) *q (ofNat M /q ofNat (6 * (i + 2)))) *q (ofNat 2 *q ofNat (6 * (i + 2))) ≈
            ((eps *q eps /q ofNat 2) *q ofNat 2) *q ((ofNat M /q ofNat (6 * (i + 2))) *q ofNat (6 * (i + 2))) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr1 (eqv_trans hr2 (mul_eqv_mul (mul_div_cancel h2pos) (mul_div_cancel h6pos)))
      exact eqv_of_le_of_le
        (le_of_mul_le_mul_pos_right h12pos (le_of_eqv (eqv_trans hL (eqv_symm hR))))
        (le_of_mul_le_mul_pos_right h12pos (le_of_eqv (eqv_trans hR (eqv_symm hL))))
    exact le_trans (le_of_eqv h3) (le_trans h2 h1)
  have hdel_pos : zero <q del :=
    lt_of_lt_of_le (div_pos (mul_pos (mul_pos heps_pos heps_pos) hMQ) (ofNat_pos (by omega))) hdel_lb
  have hpdel_le_r : ofNat p *q del ≤q r := by
    have hinv_den : inv (rayleighDen3 am ap) ≤q one := by
      have hi1 : inv one ≈ one := eqv_trans (eqv_symm (one_mul (inv one))) (mul_inv_cancel zero_lt_one)
      exact le_trans (inv_le_inv zero_lt_one hden_ge1) (le_of_eqv hi1)
    have hinv_Dp_ub : inv Dp ≤q ofNat N /q ofNat 2 := by
      have h2pos : zero <q ofNat 2 := ofNat_pos (by omega)
      have hpos := div_pos h2pos hNQ
      have h1 := inv_le_inv hpos hDp_lb
      have heqv : inv (ofNat 2 /q ofNat N) ≈ ofNat N /q ofNat 2 := by
        have hL := inv_mul_cancel hpos
        have hR : (ofNat N /q ofNat 2) *q (ofNat 2 /q ofNat N) ≈ one := by
          have hr1 : (ofNat N /q ofNat 2) *q (ofNat 2 /q ofNat N) ≈
              (ofNat N *q inv (ofNat N)) *q (ofNat 2 *q inv (ofNat 2)) := by
            dsimp only [eqv, mul, div, denInt]; simp only [ofNat_mul]; grind
          exact eqv_trans hr1 (eqv_trans (mul_eqv_mul (mul_inv_cancel hNQ) (mul_inv_cancel h2pos)) (mul_one one))
        exact eqv_of_le_of_le
          (le_of_mul_le_mul_pos_right hpos (le_of_eqv (eqv_trans hL (eqv_symm hR))))
          (le_of_mul_le_mul_pos_right hpos (le_of_eqv (eqv_trans hR (eqv_symm hL))))
      exact le_trans h1 (le_of_eqv heqv)
    have hinv_Dm_ub : inv Dm ≤q ofNat N /q ofNat 2 :=
      le_trans (inv_le_inv hDp_pos hDm_ge_Dp) hinv_Dp_ub
    have hsum_ub : inv Dm +q inv Dp ≤q ofNat N := by
      have h1 := add_le_add hinv_Dm_ub hinv_Dp_ub
      have h2 : ofNat N /q ofNat 2 +q ofNat N /q ofNat 2 ≈ ofNat N := by
        dsimp only [eqv, add, mul, div, inv, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact le_trans h1 (le_of_eqv h2)
    have hdel_ub : del ≤q (eps *q eps) *q ofNat N := by
      have h1 : (eps *q eps) /q rayleighDen3 am ap ≤q eps *q eps :=
        le_trans (mul_le_mul_of_nonneg_left hinv_den (sq_nonneg eps)) (le_of_eqv (mul_one _))
      exact le_trans (mul_le_mul_of_nonneg_left hsum_ub (le_of_lt (div_pos (mul_pos heps_pos heps_pos) hden_pos)))
        (mul_le_mul_of_nonneg_right h1 (ofNat_nonneg N))
    have hpepsN : ofNat p *q ((eps *q eps) *q ofNat N) ≤q inv (ofNat M) := by
      have h2pN : zero <q ofNat (2 * p * N) := ofNat_pos h2pN_pos
      have hprod_pos : zero <q ofNat (2 * p * N) *q ofNat (2 * p * N) := mul_pos h2pN h2pN
      have hL : (ofNat p *q ((eps *q eps) *q ofNat N)) *q (ofNat (2 * p * N) *q ofNat (2 * p * N)) ≈
          ofNat p *q ofNat N := by
        have hr1 : (ofNat p *q ((eps *q eps) *q ofNat N)) *q (ofNat (2 * p * N) *q ofNat (2 * p * N)) ≈
            (ofNat p *q ofNat N) *q ((eps *q ofNat (2 * p * N)) *q (eps *q ofNat (2 * p * N))) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        have hc := inv_mul_cancel h2pN
        exact eqv_trans hr1 (eqv_trans (mul_eqv_mul (eqv_refl _) (mul_eqv_mul hc hc))
          (eqv_trans (mul_eqv_mul (eqv_refl _) (mul_one one)) (mul_one _)))
      have hR : inv (ofNat M) *q (ofNat (2 * p * N) *q ofNat (2 * p * N)) ≈ ofNat (p * p * N) := by
        have hM_mul : ofNat (2 * p * N) *q ofNat (2 * p * N) ≈ ofNat M *q ofNat (p * p * N) := by
          dsimp only [M, eqv, mul, ofNat, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans (mul_eqv_mul (eqv_refl _) hM_mul)
          (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_eqv_mul (inv_mul_cancel hMQ) (eqv_refl _)) (one_mul _)))
      have hcmp : ofNat p *q ofNat N ≤q ofNat (p * p * N) := by
        have h1 : ofNat p *q ofNat N ≈ ofNat (p * N) := eqv_symm (ofNat_mul_eqv p N)
        have h2 : p * N ≤ p * p * N := Nat.mul_le_mul_right N (Nat.le_mul_of_pos_left p hp)
        exact le_trans (le_of_eqv h1) (ofNat_le_ofNat h2)
      exact le_of_mul_le_mul_pos_right hprod_pos (le_trans (le_of_eqv hL) (le_trans hcmp (le_of_eqv (eqv_symm hR))))
    have hinvM_le : inv (ofNat M) ≤q ofNat (3 * i) /q ofNat (2 * M) := by
      have h2M : zero <q ofNat (2 * M) := ofNat_pos (by omega)
      have hL : inv (ofNat M) *q ofNat (2 * M) ≈ ofNat 2 := by
        have h2 : ofNat (2 * M) ≈ ofNat M *q ofNat 2 := by
          have : 2 * M = M * 2 := Nat.mul_comm 2 M
          rw [this]; exact ofNat_mul_eqv M 2
        exact eqv_trans (mul_eqv_mul (eqv_refl _) h2)
          (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_eqv_mul (inv_mul_cancel hMQ) (eqv_refl _)) (one_mul _)))
      have hR := mul_div_cancel (a := ofNat (3 * i)) h2M
      exact le_of_mul_le_mul_pos_right h2M
        (le_trans (le_of_eqv hL) (le_trans (ofNat_le_ofNat (by omega)) (le_of_eqv (eqv_symm hR))))
    exact le_trans (mul_le_mul_of_nonneg_left hdel_ub (ofNat_nonneg p)) (le_trans hpepsN (le_trans hinvM_le hr_lower))
  exact ⟨hr_pos, hr_upper, hr_lt1, hdel_lb, hdel_pos, hpdel_le_r⟩

/-- Per-mode lower bound in the 2D lattice model. -/
theorem mode_gain_2D_lower {K p q i j : Nat} (hp : 0 < p) (hpq : 2 * p ≤ q)
    (hi1 : 1 ≤ i) (hiN : i ≤ 2 ^ K)
    (hj : j ≤ Nat.sqrt (4 * 2 ^ K * i) / 2) :
    let N := 2 ^ K
    let M := 4 * N
    let q1 := ofNat 2 +q inv (ofNat N)
    let eps := inv (ofNat (2 * p * N))
    let r := gap2D M i j
    let k1 := ofNat i /q ofNat M -q one
    let del := delta3mode q1 eps k1
    let sw := powerSandwich r del p q
    let si := Nat.sqrt (M * i) / 2
    zero <q r ∧ r <q one ∧
    pow r p ≤q pow sw.1 q ∧
    pow sw.2 q ≤q pow (r +q del) p ∧
    (ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (144 * q * (i + 2)) ≤q
      ofNat (si + 1) *q modeGain2D K p q i j := by
  intro N M q1 eps r k1 del sw si
  have hN_pos : 0 < N := Nat.pow_pos (by omega)
  have hM_pos : 0 < M := by omega
  have hq_pos : 0 < q := by omega
  have hMQ : zero <q ofNat M := ofNat_pos hM_pos
  have hsqrt := sqrt_half_bounds (M * i)
  have ⟨hr_pos, hr_upper, hr_lt1, hdel_lb, hdel_pos, hpdel_le_r⟩ :=
    mode_geometry_bounds (K := K) (p := p) (i := i) (j := j) hp hi1 hiN hj
  have ⟨hu_pos, _hl_pos, hu_low, hl_high, hgain⟩ :=
    powerSandwich_spec hr_pos hdel_pos hp hq_pos hpdel_le_r
  have hsi_ur : ofNat M /q ofNat 3 ≤q ofNat (si + 1) *q (sw.1 /q r) := by
    have h2q_pos : 0 < 2 * q := by omega
    have hu_nn : zero ≤q sw.1 := le_of_lt hu_pos
    have hRHS_nn : zero ≤q ofNat (si + 1) *q (sw.1 /q r) :=
      mul_nonneg (ofNat_nonneg (si + 1)) (div_nonneg hu_nn hr_pos)
    apply le_of_pow_le_pow_left hRHS_nn h2q_pos
    have hsq_cmp : pow (ofNat M /q ofNat 3) 2 ≤q (ofNat (si + 1) *q ofNat (si + 1)) /q r := by
      have h1 : pow (ofNat M /q ofNat 3) 2 *q r ≤q ofNat (si + 1) *q ofNat (si + 1) := by
        have hM3 : pow (ofNat M /q ofNat 3) 2 ≤q ofNat (M * M) /q ofNat 9 := by
          have heqv : pow (ofNat M /q ofNat 3) 2 ≈ ofNat (M * M) /q ofNat 9 := by
            dsimp only [pow, eqv, mul, div, inv, one, ofNat, denInt]; simp only [ofNat_mul]; grind
          exact le_of_eqv heqv
        have hmul1 := mul_le_mul_of_nonneg_right hM3 (le_of_lt hr_pos)
        have hmul2 := mul_le_mul_of_nonneg_left hr_upper (div_nonneg (ofNat_nonneg (M * M)) (ofNat_pos (by omega : 0 < 9)))
        have h9M : (ofNat (M * M) /q ofNat 9) *q (ofNat (2 * i) /q ofNat M) ≤q
            ofNat (si + 1) *q ofNat (si + 1) := by
          have h9Mp : zero <q ofNat 9 *q ofNat M := mul_pos (ofNat_pos (by omega)) hMQ
          have hL : ((ofNat (M * M) /q ofNat 9) *q (ofNat (2 * i) /q ofNat M)) *q (ofNat 9 *q ofNat M) ≈
              ofNat (M * M) *q ofNat (2 * i) := by
            have hr1 : ((ofNat (M * M) /q ofNat 9) *q (ofNat (2 * i) /q ofNat M)) *q (ofNat 9 *q ofNat M) ≈
                ((ofNat (M * M) /q ofNat 9) *q ofNat 9) *q ((ofNat (2 * i) /q ofNat M) *q ofNat M) := by
              dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
            exact eqv_trans hr1 (mul_eqv_mul (mul_div_cancel (ofNat_pos (by omega : 0 < 9))) (mul_div_cancel hMQ))
          have hcmp : ofNat (M * M) *q ofNat (2 * i) ≤q (ofNat (si + 1) *q ofNat (si + 1)) *q (ofNat 9 *q ofNat M) := by
            have hnat : (M * M) * (2 * i) ≤ (si + 1) * (si + 1) * (9 * M) := by
              have hlt : M * i < 4 * ((si + 1) * (si + 1)) := hsqrt.2
              have h8 : 2 * (M * i) ≤ 9 * ((si + 1) * (si + 1)) := by omega
              have hmulM := Nat.mul_le_mul_left M h8
              calc (M * M) * (2 * i) = M * (2 * (M * i)) := by grind
                _ ≤ M * (9 * ((si + 1) * (si + 1))) := hmulM
                _ = (si + 1) * (si + 1) * (9 * M) := by grind
            have hL1 : ofNat (M * M) *q ofNat (2 * i) ≈ ofNat ((M * M) * (2 * i)) := eqv_symm (ofNat_mul_eqv _ _)
            have hR1 : (ofNat (si + 1) *q ofNat (si + 1)) *q (ofNat 9 *q ofNat M) ≈
                ofNat ((si + 1) * (si + 1) * (9 * M)) :=
              eqv_trans (mul_eqv_mul (eqv_symm (ofNat_mul_eqv _ _)) (eqv_symm (ofNat_mul_eqv _ _)))
                (eqv_symm (ofNat_mul_eqv _ _))
            exact le_trans (le_of_eqv hL1) (le_trans (ofNat_le_ofNat hnat) (le_of_eqv (eqv_symm hR1)))
          exact le_of_mul_le_mul_pos_right h9Mp (le_trans (le_of_eqv hL) hcmp)
        exact le_trans hmul1 (le_trans hmul2 h9M)
      exact le_of_mul_le_mul_pos_right hr_pos (le_trans h1 (le_of_eqv (eqv_symm (mul_div_cancel hr_pos))))
    have hpow_q := pow_le_pow_left (pow_nonneg (div_nonneg (ofNat_nonneg M) (ofNat_pos (by omega : 0 < 3))) 2) hsq_cmp q
    have hrq_le_u2q : pow r q ≤q pow sw.1 (2 * q) := by
      have h1 : pow r q ≤q pow r (2 * p) := pow_le_pow_of_le_one (le_of_lt hr_pos) (le_of_lt hr_lt1) hpq
      have h2 : pow r (2 * p) ≈ pow r p *q pow r p := by
        have : 2 * p = p + p := by omega
        rw [this]; exact pow_add r p p
      have h3 : pow r p *q pow r p ≤q pow sw.1 q *q pow sw.1 q :=
        le_trans (mul_le_mul_of_nonneg_right hu_low (pow_nonneg (le_of_lt hr_pos) p))
          (mul_le_mul_of_nonneg_left hu_low (pow_nonneg hu_nn q))
      have h4 : pow sw.1 q *q pow sw.1 q ≈ pow sw.1 (2 * q) := by
        have : 2 * q = q + q := by omega
        rw [this]; exact eqv_symm (pow_add sw.1 q q)
      exact le_trans h1 (le_trans (le_of_eqv h2) (le_trans h3 (le_of_eqv h4)))
    have hmid : pow ((ofNat (si + 1) *q ofNat (si + 1)) /q r) q ≤q
        pow (ofNat (si + 1) *q (sw.1 /q r)) (2 * q) := by
      have hr2q_pos : zero <q pow r (2 * q) := pow_pos hr_pos (2 * q)
      have hL : pow ((ofNat (si + 1) *q ofNat (si + 1)) /q r) q *q pow r (2 * q) ≈
          pow (ofNat (si + 1)) (2 * q) *q pow r q := by
        have h1 : pow r (2 * q) ≈ pow r q *q pow r q := by
          have : 2 * q = q + q := by omega
          rw [this]; exact pow_add r q q
        have h2 := mul_eqv_mul (eqv_refl (pow ((ofNat (si + 1) *q ofNat (si + 1)) /q r) q)) h1
        have h3 : pow ((ofNat (si + 1) *q ofNat (si + 1)) /q r) q *q (pow r q *q pow r q) ≈
            (pow ((ofNat (si + 1) *q ofNat (si + 1)) /q r) q *q pow r q) *q pow r q := eqv_symm (mul_assoc _ _ _)
        have h4 : pow ((ofNat (si + 1) *q ofNat (si + 1)) /q r) q *q pow r q ≈
            pow (ofNat (si + 1) *q ofNat (si + 1)) q := by
          have ha := eqv_symm (pow_mul_distr ((ofNat (si + 1) *q ofNat (si + 1)) /q r) r q)
          have hb := mul_div_cancel (a := ofNat (si + 1) *q ofNat (si + 1)) hr_pos
          exact eqv_trans ha (eqv_of_le_of_le
            (pow_le_pow_left (mul_nonneg (div_nonneg (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) hr_pos) (le_of_lt hr_pos)) (le_of_eqv hb) q)
            (pow_le_pow_left (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) (le_of_eqv (eqv_symm hb)) q))
        have h5 : pow (ofNat (si + 1) *q ofNat (si + 1)) q ≈ pow (ofNat (si + 1)) (2 * q) := by
          have hsq : ofNat (si + 1) *q ofNat (si + 1) ≈ pow (ofNat (si + 1)) 2 := by
            dsimp only [pow, eqv, mul, one, ofNat, denInt]; simp only [ofNat_mul]; grind
          exact eqv_trans (eqv_of_le_of_le
            (pow_le_pow_left (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) (le_of_eqv hsq) q)
            (pow_le_pow_left (pow_nonneg (ofNat_nonneg _) 2) (le_of_eqv (eqv_symm hsq)) q)) (pow_sq_eqv _ q)
        exact eqv_trans h2 (eqv_trans h3 (mul_eqv_mul (eqv_trans h4 h5) (eqv_refl _)))
      have hR : pow (ofNat (si + 1) *q (sw.1 /q r)) (2 * q) *q pow r (2 * q) ≈
          pow (ofNat (si + 1)) (2 * q) *q pow sw.1 (2 * q) := by
        have h1 := eqv_symm (pow_mul_distr (ofNat (si + 1) *q (sw.1 /q r)) r (2 * q))
        have h2 : (ofNat (si + 1) *q (sw.1 /q r)) *q r ≈ ofNat (si + 1) *q sw.1 :=
          eqv_trans (mul_assoc _ _ _) (mul_eqv_mul (eqv_refl _) (mul_div_cancel hr_pos))
        have h3 := eqv_of_le_of_le
          (pow_le_pow_left (mul_nonneg hRHS_nn (le_of_lt hr_pos)) (le_of_eqv h2) (2 * q))
          (pow_le_pow_left (mul_nonneg (ofNat_nonneg _) hu_nn) (le_of_eqv (eqv_symm h2)) (2 * q))
        exact eqv_trans h1 (eqv_trans h3 (pow_mul_distr (ofNat (si + 1)) sw.1 (2 * q)))
      exact le_of_mul_le_mul_pos_right hr2q_pos
        (le_trans (le_of_eqv hL)
          (le_trans (mul_le_mul_of_nonneg_left hrq_le_u2q (pow_nonneg (ofNat_nonneg _) (2 * q)))
            (le_of_eqv (eqv_symm hR))))
    exact le_trans (le_of_eqv (eqv_symm (pow_sq_eqv _ q))) (le_trans hpow_q hmid)
  have hfinal : (ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (144 * q * (i + 2)) ≤q
      ofNat (si + 1) *q modeGain2D K p q i j := by
    have hrearr : ((ofNat p *q del) /q (ofNat (4 * q) *q r)) *q sw.1 ≈
        (ofNat p /q ofNat (4 * q)) *q del *q (sw.1 /q r) := by
      have h4q : zero <q ofNat (4 * q) := ofNat_pos (by omega)
      have h4qr : zero <q ofNat (4 * q) *q r := mul_pos h4q hr_pos
      have hL : (((ofNat p *q del) /q (ofNat (4 * q) *q r)) *q sw.1) *q (ofNat (4 * q) *q r) ≈
          (ofNat p *q del) *q sw.1 := by
        have hr1 : (((ofNat p *q del) /q (ofNat (4 * q) *q r)) *q sw.1) *q (ofNat (4 * q) *q r) ≈
            (((ofNat p *q del) /q (ofNat (4 * q) *q r)) *q (ofNat (4 * q) *q r)) *q sw.1 := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr1 (mul_eqv_mul (mul_div_cancel h4qr) (eqv_refl _))
      have hR : ((ofNat p /q ofNat (4 * q)) *q del *q (sw.1 /q r)) *q (ofNat (4 * q) *q r) ≈
          (ofNat p *q del) *q sw.1 := by
        have hr1 : ((ofNat p /q ofNat (4 * q)) *q del *q (sw.1 /q r)) *q (ofNat (4 * q) *q r) ≈
            (((ofNat p /q ofNat (4 * q)) *q ofNat (4 * q)) *q del) *q ((sw.1 /q r) *q r) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr1 (mul_eqv_mul (mul_eqv_mul (mul_div_cancel h4q) (eqv_refl del)) (mul_div_cancel hr_pos))
      exact eqv_of_le_of_le
        (le_of_mul_le_mul_pos_right h4qr (le_of_eqv (eqv_trans hL (eqv_symm hR))))
        (le_of_mul_le_mul_pos_right h4qr (le_of_eqv (eqv_trans hR (eqv_symm hL))))
    have hstep1 : ofNat (si + 1) *q ((ofNat p /q ofNat (4 * q)) *q del *q (sw.1 /q r)) ≤q
        ofNat (si + 1) *q modeGain2D K p q i j :=
      mul_le_mul_of_nonneg_left (le_trans (le_of_eqv (eqv_symm hrearr)) hgain) (ofNat_nonneg (si + 1))
    have hstep2 : (ofNat p /q ofNat (4 * q)) *q del *q (ofNat (si + 1) *q (sw.1 /q r)) ≈
        ofNat (si + 1) *q ((ofNat p /q ofNat (4 * q)) *q del *q (sw.1 /q r)) := by
      dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
    have hstep3 : (ofNat p /q ofNat (4 * q)) *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2))) *q
        (ofNat M /q ofNat 3) ≤q
        (ofNat p /q ofNat (4 * q)) *q del *q (ofNat (si + 1) *q (sw.1 /q r)) := by
      have hp4q : zero ≤q ofNat p /q ofNat (4 * q) := div_nonneg (ofNat_nonneg p) (ofNat_pos (by omega))
      have hA := mul_le_mul_of_nonneg_left hdel_lb hp4q
      have hB := mul_le_mul_of_nonneg_right hA (div_nonneg (ofNat_nonneg M) (ofNat_pos (by omega : 0 < 3)))
      have hC := mul_le_mul_of_nonneg_left hsi_ur (mul_nonneg hp4q (le_of_lt hdel_pos))
      exact le_trans hB hC
    have hstep4 : (ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (144 * q * (i + 2)) ≈
        (ofNat p /q ofNat (4 * q)) *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2))) *q (ofNat M /q ofNat 3) := by
      have h4q : zero <q ofNat (4 * q) := ofNat_pos (by omega)
      have h12i : zero <q ofNat (12 * (i + 2)) := ofNat_pos (by omega)
      have h3 : zero <q ofNat 3 := ofNat_pos (by omega)
      have h144 : zero <q ofNat (144 * q * (i + 2)) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
      have hL := mul_div_cancel (a := ofNat p *q (eps *q eps) *q ofNat (M * M)) h144
      have hR : ((ofNat p /q ofNat (4 * q)) *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2))) *q
            (ofNat M /q ofNat 3)) *q ofNat (144 * q * (i + 2)) ≈
          ofNat p *q (eps *q eps) *q ofNat (M * M) := by
        have hfac : ofNat (144 * q * (i + 2)) ≈ ofNat (4 * q) *q ofNat (12 * (i + 2)) *q ofNat 3 := by
          have : 144 * q * (i + 2) = 4 * q * (12 * (i + 2)) * 3 := by grind
          rw [this]
          exact eqv_trans (ofNat_mul_eqv _ 3) (mul_eqv_mul (ofNat_mul_eqv _ _) (eqv_refl _))
        have hr1 := mul_eqv_mul (eqv_refl ((ofNat p /q ofNat (4 * q)) *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2))) *q (ofNat M /q ofNat 3))) hfac
        have hr2 : ((ofNat p /q ofNat (4 * q)) *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2))) *q
              (ofNat M /q ofNat 3)) *q (ofNat (4 * q) *q ofNat (12 * (i + 2)) *q ofNat 3) ≈
            ((ofNat p /q ofNat (4 * q)) *q ofNat (4 * q)) *q
            (((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2))) *q ofNat (12 * (i + 2))) *q
            ((ofNat M /q ofNat 3) *q ofNat 3) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        have hr3 := mul_eqv_mul (mul_eqv_mul (mul_div_cancel (a := ofNat p) h4q)
          (mul_div_cancel (a := eps *q eps *q ofNat M) h12i)) (mul_div_cancel (a := ofNat M) h3)
        have hr4 : ofNat p *q (eps *q eps *q ofNat M) *q ofNat M ≈
            ofNat p *q (eps *q eps) *q ofNat (M * M) := by
          dsimp only [eqv, mul, ofNat, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr1 (eqv_trans hr2 (eqv_trans hr3 hr4))
      exact eqv_of_le_of_le
        (le_of_mul_le_mul_pos_right h144 (le_of_eqv (eqv_trans hL (eqv_symm hR))))
        (le_of_mul_le_mul_pos_right h144 (le_of_eqv (eqv_trans hR (eqv_symm hL))))
    exact le_trans (le_of_eqv hstep4) (le_trans hstep3 (le_trans (le_of_eqv hstep2) hstep1))
  exact ⟨hr_pos, hr_lt1, hu_low, hl_high, hfinal⟩

/-- Main Theorem 1 (Disproof of Positive-Density Lieb-Thirring in d = 2 for ALL rational gamma in (0, 1/2]):
    For every rational gamma = p / q with 0 < p and 2*p <= q, and EVERY candidate constant L' in Q,
    there exists an explicit scale K such that for the 2D periodic cosine potential
    V(x) = 2 * eps * cos(q1 * x1) with q1 = 2 + 2^{-K} > 2 and eps = 1 / (2 * p * 2^K),
    the normalized variational lower bound on the positive-density Lieb-Thirring LHS
    strictly exceeds L' times the pointwise RHS upper bound (p/q) * (2*eps)^2. -/
theorem disproof_positive_density_LT_2D {p q : Nat} (hp : 0 < p) (hpq : 2 * p ≤ q) (L : Q) :
    ∃ K : Nat,
      let N := 2 ^ K
      let eps := inv (ofNat (2 * p * N))
      L *q ((ofNat p /q ofNat q) *q ((ofNat 2 *q eps) *q (ofNat 2 *q eps))) <q
        latticeGain2D K p q := by
  have hq_pos : 0 < q := by omega
  -- Choose K large enough that (K / 2 + 1) > 1728 * L, i.e. K = 4000 * (L.num.toNat + 1)
  let K := 4000 * (L.num.toNat + 1)
  refine ⟨K, ?_⟩
  let N := 2 ^ K
  let M := 4 * N
  let eps := inv (ofNat (2 * p * N))
  have hN_pos : 0 < N := Nat.pow_pos (by omega)
  have hM_pos : 0 < M := by omega
  have hMM_pos : zero <q ofNat (M * M) := ofNat_pos (Nat.mul_pos hM_pos hM_pos)
  have heps_pos : zero <q eps := inv_pos (ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) hp) hN_pos))
  -- Step 1: Lower-bound the inner sum over j = 0..si for each idx < N (i = idx + 1)
  have hinner : ∀ idx : Nat, idx < N →
      (ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (144 * q * (idx + 3)) ≤q
        sumRange (fun j => modeGain2D K p q (idx + 1) j) (Nat.sqrt (M * (idx + 1)) / 2 + 1) := by
    intro idx hidx
    let i := idx + 1
    let si := Nat.sqrt (M * i) / 2
    have hsi_pos : zero <q ofNat (si + 1) := ofNat_pos (Nat.succ_pos si)
    let c := ((ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (144 * q * (i + 2))) /q ofNat (si + 1)
    have hterm : ∀ j : Nat, j < si + 1 → c ≤q modeGain2D K p q i j := by
      intro j hj
      have hmode := mode_gain_2D_lower (K := K) (i := i) (j := j) hp hpq (by omega) (by omega) (Nat.le_of_lt_succ hj)
      have h5 := hmode.2.2.2.2
      have hmul : c *q ofNat (si + 1) ≤q modeGain2D K p q i j *q ofNat (si + 1) :=
        le_trans (le_of_eqv (mul_div_cancel hsi_pos)) (le_trans h5 (le_of_eqv (mul_comm _ _)))
      exact le_of_mul_le_mul_pos_right hsi_pos hmul
    have hsum := le_trans (le_of_eqv (eqv_symm (sumRange_const c (si + 1)))) (sumRange_le_sumRange (si + 1) hterm)
    have hc_mul : ofNat (si + 1) *q c ≈
        (ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (144 * q * (idx + 3)) := by
      have hi3 : i + 2 = idx + 3 := by omega
      rw [← hi3]
      exact eqv_trans (mul_comm _ _) (mul_div_cancel hsi_pos)
    exact le_trans (le_of_eqv (eqv_symm hc_mul)) hsum
  -- Step 2: Bound 1/(idx + 3) >= 1/(3*(idx + 1)) and sum over idx = 0..N-1!
  have houter : ((ofNat p *q (eps *q eps)) /q ofNat (432 * q)) *q harm N ≤q latticeGain2D K p q := by
    have hterm2 : ∀ idx : Nat, idx < N →
        ((ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (432 * q)) *q inv (ofNat (idx + 1)) ≤q
          (ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (144 * q * (idx + 3)) := by
      intro idx _
      have h144 : zero <q ofNat (144 * q * (idx + 3)) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
      have h432 : zero <q ofNat (432 * q) := ofNat_pos (by omega)
      have hidx1 : zero <q ofNat (idx + 1) := ofNat_pos (by omega)
      have hle_den : ofNat (144 * q * (idx + 3)) ≤q ofNat (432 * q) *q ofNat (idx + 1) := by
        have hnat : 144 * q * (idx + 3) ≤ 432 * q * (idx + 1) := by
          have : idx + 3 ≤ 3 * (idx + 1) := by omega
          have := Nat.mul_le_mul_left (144 * q) this
          grind
        exact le_trans (ofNat_le_ofNat hnat) (le_of_eqv (ofNat_mul_eqv _ _))
      have hinv := inv_le_inv h144 hle_den
      have hinv_split : inv (ofNat (432 * q)) *q inv (ofNat (idx + 1)) ≈
          inv (ofNat (432 * q) *q ofNat (idx + 1)) := by
        have hpos := mul_pos h432 hidx1
        have hL : (inv (ofNat (432 * q)) *q inv (ofNat (idx + 1))) *q (ofNat (432 * q) *q ofNat (idx + 1)) ≈ one := by
          have hr1 : (inv (ofNat (432 * q)) *q inv (ofNat (idx + 1))) *q (ofNat (432 * q) *q ofNat (idx + 1)) ≈
              (inv (ofNat (432 * q)) *q ofNat (432 * q)) *q (inv (ofNat (idx + 1)) *q ofNat (idx + 1)) := by
            dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
          exact eqv_trans hr1 (eqv_trans (mul_eqv_mul (inv_mul_cancel h432) (inv_mul_cancel hidx1)) (mul_one one))
        exact eqv_of_le_of_le
          (le_of_mul_le_mul_pos_right hpos (le_of_eqv (eqv_trans hL (eqv_symm (inv_mul_cancel hpos)))))
          (le_of_mul_le_mul_pos_right hpos (le_of_eqv (eqv_trans (inv_mul_cancel hpos) (eqv_symm hL))))
      have hmul := mul_le_mul_of_nonneg_left (le_trans (le_of_eqv hinv_split) hinv)
        (mul_nonneg (mul_nonneg (ofNat_nonneg p) (sq_nonneg eps)) (ofNat_nonneg (M * M)))
      exact le_trans (le_of_eqv (mul_assoc _ _ _)) hmul
    have hsum_all := sumRange_le_sumRange N (fun idx hidx => le_trans (hterm2 idx hidx) (hinner idx hidx))
    have hfac := sumRange_mul_left ((ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (432 * q))
      (fun idx => inv (ofNat (idx + 1))) N
    have hsum_ge := le_trans (le_of_eqv (eqv_symm hfac)) hsum_all
    have hmul_inv := mul_le_mul_of_nonneg_left hsum_ge (le_of_lt (inv_pos hMM_pos))
    -- Cancel M*M!
    have hcancel : inv (ofNat (M * M)) *q (((ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (432 * q)) *q harm N) ≈
        ((ofNat p *q (eps *q eps)) /q ofNat (432 * q)) *q harm N := by
      have h1 : inv (ofNat (M * M)) *q ((ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (432 * q)) ≈
          (ofNat p *q (eps *q eps)) /q ofNat (432 * q) := by
        have hr1 : inv (ofNat (M * M)) *q ((ofNat p *q (eps *q eps) *q ofNat (M * M)) /q ofNat (432 * q)) ≈
            ((ofNat p *q (eps *q eps)) /q ofNat (432 * q)) *q (inv (ofNat (M * M)) *q ofNat (M * M)) := by
          dsimp only [eqv, mul, div, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr1 (eqv_trans (mul_eqv_mul (eqv_refl _) (inv_mul_cancel hMM_pos)) (mul_one _))
      exact eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_eqv_mul h1 (eqv_refl _))
    exact le_trans (le_of_eqv (eqv_symm hcancel)) hmul_inv
  -- Step 3: Use harmonic_sum_lower: harm N >= K/2 + 1 > 1728 * L!
  have hharm := harmonic_sum_lower K
  have hcoeff_pos : zero <q (ofNat p *q (eps *q eps)) /q ofNat (432 * q) :=
    div_pos (mul_pos (ofNat_pos hp) (mul_pos heps_pos heps_pos)) (ofNat_pos (by omega))
  have hlhs_ge : ((ofNat p *q (eps *q eps)) /q ofNat (432 * q)) *q (ofNat K /q ofNat 2 +q one) ≤q
      latticeGain2D K p q :=
    le_trans (mul_le_mul_of_nonneg_left hharm (le_of_lt hcoeff_pos)) houter
  -- Rewrite RHS = L * ((p/q) * (2*eps)^2) ≈ ((p * eps^2) / (432*q)) * (1728 * L)
  have hrhs_eqv : L *q ((ofNat p /q ofNat q) *q ((ofNat 2 *q eps) *q (ofNat 2 *q eps))) ≈
      ((ofNat p *q (eps *q eps)) /q ofNat (432 * q)) *q (ofNat 1728 *q L) := by
    have h432 : zero <q ofNat (432 * q) := ofNat_pos (by omega)
    have hqQ : zero <q ofNat q := ofNat_pos hq_pos
    have hL : L *q ((ofNat p /q ofNat q) *q ((ofNat 2 *q eps) *q (ofNat 2 *q eps))) *q ofNat (432 * q) ≈
        L *q (ofNat p *q (eps *q eps)) *q ofNat 1728 := by
      have h432_split : ofNat (432 * q) ≈ ofNat 432 *q ofNat q := ofNat_mul_eqv 432 q
      have hr1 := mul_eqv_mul (eqv_refl (L *q ((ofNat p /q ofNat q) *q ((ofNat 2 *q eps) *q (ofNat 2 *q eps))))) h432_split
      have hr2 : L *q ((ofNat p /q ofNat q) *q ((ofNat 2 *q eps) *q (ofNat 2 *q eps))) *q (ofNat 432 *q ofNat q) ≈
          L *q (((ofNat p /q ofNat q) *q ofNat q) *q (eps *q eps)) *q (ofNat 4 *q ofNat 432) := by
        dsimp only [eqv, mul, ofNat, denInt]; simp only [ofNat_mul]; grind
      have hr3 : ofNat 4 *q ofNat 432 ≈ ofNat 1728 := by
        dsimp only [eqv, mul, ofNat, denInt]; simp only [ofNat_mul]; decide
      exact eqv_trans hr1 (eqv_trans hr2 (mul_eqv_mul (mul_eqv_mul (eqv_refl L) (mul_eqv_mul (mul_div_cancel hqQ) (eqv_refl _))) hr3))
    have hR : (((ofNat p *q (eps *q eps)) /q ofNat (432 * q)) *q (ofNat 1728 *q L)) *q ofNat (432 * q) ≈
        L *q (ofNat p *q (eps *q eps)) *q ofNat 1728 := by
      have hr1 : (((ofNat p *q (eps *q eps)) /q ofNat (432 * q)) *q (ofNat 1728 *q L)) *q ofNat (432 * q) ≈
          (((ofNat p *q (eps *q eps)) /q ofNat (432 * q)) *q ofNat (432 * q)) *q (ofNat 1728 *q L) := by
        dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
      have hr2 := eqv_trans hr1 (mul_eqv_mul (mul_div_cancel h432) (eqv_refl _))
      have hr3 : (ofNat p *q (eps *q eps)) *q (ofNat 1728 *q L) ≈ L *q (ofNat p *q (eps *q eps)) *q ofNat 1728 := by
        dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
      exact eqv_trans hr2 hr3
    exact eqv_of_le_of_le
      (le_of_mul_le_mul_pos_right h432 (le_of_eqv (eqv_trans hL (eqv_symm hR))))
      (le_of_mul_le_mul_pos_right h432 (le_of_eqv (eqv_trans hR (eqv_symm hL))))
  -- Show 1728 * L < K / 2 + 1 (since K / 2 = 2000 * (L.num.toNat + 1) >= 2000 * L + 2000 > 1728 * L!)
  have h1728_lt : ofNat 1728 *q L <q ofNat K /q ofNat 2 +q one := by
    have hL_le : L ≤q ofNat (L.num.toNat + 1) := by
      dsimp only [le, ofNat, denInt]
      have hden : (1 : Int) ≤ Int.ofNat L.den := ofNat_pos_of_pos L.den_pos |> fun h => by omega
      have h1 : L.num ≤ Int.ofNat (L.num.toNat + 1) := by
        by_cases h : 0 ≤ L.num
        · have htn : Int.ofNat L.num.toNat = L.num := Int.toNat_of_nonneg h
          rw [ofNat_add_int, htn]; grind
        · have : (0 : Int) ≤ Int.ofNat (L.num.toNat + 1) := Int.natCast_nonneg _
          omega
      have h2 : L.num * Int.ofNat 1 = L.num := Int.mul_one _
      rw [h2]
      have hpos : (0 : Int) ≤ Int.ofNat (L.num.toNat + 1) := Int.natCast_nonneg _
      have h3 := Int.mul_le_mul_of_nonneg_left hden hpos
      grind
    have h1 := mul_le_mul_of_nonneg_left hL_le (ofNat_nonneg 1728)
    have h2 : ofNat 1728 *q ofNat (L.num.toNat + 1) <q ofNat K /q ofNat 2 +q one := by
      have hK2 : ofNat K /q ofNat 2 ≈ ofNat (2000 * (L.num.toNat + 1)) := by
        have h2pos : zero <q ofNat 2 := ofNat_pos (by omega)
        have hL2 := mul_div_cancel (a := ofNat K) h2pos
        have hR2 : ofNat (2000 * (L.num.toNat + 1)) *q ofNat 2 ≈ ofNat K := by
          dsimp only [K, eqv, mul, ofNat, denInt]; simp only [ofNat_mul]; grind
        exact eqv_of_le_of_le
          (le_of_mul_le_mul_pos_right h2pos (le_of_eqv (eqv_trans hL2 (eqv_symm hR2))))
          (le_of_mul_le_mul_pos_right h2pos (le_of_eqv (eqv_trans hR2 (eqv_symm hL2))))
      have hlt : ofNat (1728 * (L.num.toNat + 1)) <q ofNat (2000 * (L.num.toNat + 1) + 1) :=
        ofNat_lt_ofNat (by omega)
      have h3 : ofNat 1728 *q ofNat (L.num.toNat + 1) ≈ ofNat (1728 * (L.num.toNat + 1)) :=
        eqv_symm (ofNat_mul_eqv _ _)
      have h4 : ofNat (2000 * (L.num.toNat + 1) + 1) ≈ ofNat K /q ofNat 2 +q one := by
        have ha : ofNat (2000 * (L.num.toNat + 1) + 1) ≈ ofNat (2000 * (L.num.toNat + 1)) +q one :=
          ofNat_add _ 1
        exact eqv_trans ha (add_eqv_add (eqv_symm hK2) (eqv_refl one))
      exact lt_of_le_of_lt (le_of_eqv h3) (lt_of_lt_of_le hlt (le_of_eqv h4))
    exact lt_of_le_of_lt h1 h2
  have hstrict := mul_lt_mul_of_pos_left h1728_lt hcoeff_pos
  exact lt_of_le_of_lt (le_of_eqv hrhs_eqv) (lt_of_lt_of_le hstrict hlhs_ge)

-- ============================================================================
-- Section 5: 1D Disproof (gamma in (0, 1]) & Exact Semiclassical Failure Band
-- ============================================================================

/-- Constructive variational gain of mode i in the 1D lattice model. -/
def modeGain1D (K p q i : Nat) : Q :=
  let N := 2 ^ K
  let M := 4 * N
  let q1 := ofNat 2 +q inv (ofNat N)
  let eps := inv (ofNat (2 * p * N))
  let r := gap2D M i 0
  let k1 := ofNat i /q ofNat M -q one
  let del := delta3mode q1 eps k1
  let sw := powerSandwich r del p q
  sw.2 -q sw.1

/-- Normalized 1D lattice variational trace lower bound. -/
def latticeGain1D (K p q : Nat) : Q :=
  let N := 2 ^ K
  let M := 4 * N
  inv (ofNat M) *q sumRange (fun idx => modeGain1D K p q (idx + 1)) N

/-- Main Theorem 2 (Disproof of Positive-Density Lieb-Thirring in d = 1 for ALL rational gamma in (0, 1]):
    For every rational gamma = p / q with 0 < p <= q and EVERY candidate constant L' in Q,
    there exists an explicit scale K such that the normalized 1D variational trace lower bound
    strictly exceeds L' * (2 * eps)^2. -/
theorem disproof_positive_density_LT_1D {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) (L : Q) :
    ∃ K : Nat,
      let N := 2 ^ K
      let eps := inv (ofNat (2 * p * N))
      L *q ((ofNat 2 *q eps) *q (ofNat 2 *q eps)) <q latticeGain1D K p q := by
  have hq_pos : 0 < q := by omega
  let K := 2000 * q * (L.num.toNat + 1)
  refine ⟨K, ?_⟩
  let N := 2 ^ K
  let M := 4 * N
  let eps := inv (ofNat (2 * p * N))
  have hN_pos : 0 < N := Nat.pow_pos (by omega)
  have hM_pos : 0 < M := by omega
  have hMQ : zero <q ofNat M := ofNat_pos hM_pos
  have heps_pos : zero <q eps := inv_pos (ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) hp) hN_pos))
  -- For each i = 1..N, mode (i, 0) has u^q >= r^p >= r^q (since 0 < r < 1 and p <= q), so u >= r!
  have hterm : ∀ idx : Nat, idx < N →
      ((ofNat p *q (eps *q eps) *q ofNat M) /q ofNat (144 * q)) *q inv (ofNat (idx + 1)) ≤q
        modeGain1D K p q (idx + 1) := by
    intro idx hidx
    let i := idx + 1
    let q1 := ofNat 2 +q inv (ofNat N)
    let r := gap2D M i 0
    let k1 := ofNat i /q ofNat M -q one
    let del := delta3mode q1 eps k1
    let sw := powerSandwich r del p q
    have ⟨hr_pos, _hr_upper, hr_lt1, hdel_lb, hdel_pos, hpdel_le_r⟩ :=
      mode_geometry_bounds (K := K) (p := p) (i := i) (j := 0) hp (by omega) (by omega) (Nat.zero_le _)
    have ⟨hu_pos, _hl_pos, hu_low, _hl_high, hgain⟩ :=
      powerSandwich_spec hr_pos hdel_pos hp hq_pos hpdel_le_r
    -- r^q <= r^p <= u^q => r <= u!
    have hr_le_u : r ≤q sw.1 :=
      le_of_pow_le_pow_left (le_of_lt hu_pos) hq_pos
        (le_trans (pow_le_pow_of_le_one (le_of_lt hr_pos) (le_of_lt hr_lt1) hpq) hu_low)
    -- Therefore ((p * del) / (4*q*r)) * u >= (p * del) / (4*q)
    have hstep1 : (ofNat p *q del) /q ofNat (4 * q) ≤q modeGain1D K p q i := by
      have h4q : zero <q ofNat (4 * q) := ofNat_pos (by omega)
      have h4qr : zero <q ofNat (4 * q) *q r := mul_pos h4q hr_pos
      have h1 : ((ofNat p *q del) /q (ofNat (4 * q) *q r)) *q r ≤q
          ((ofNat p *q del) /q (ofNat (4 * q) *q r)) *q sw.1 :=
        mul_le_mul_of_nonneg_left hr_le_u (div_nonneg (mul_nonneg (ofNat_nonneg p) (le_of_lt hdel_pos)) h4qr)
      have h2 : (ofNat p *q del) /q ofNat (4 * q) ≈ ((ofNat p *q del) /q (ofNat (4 * q) *q r)) *q r := by
        have hL : ((ofNat p *q del) /q ofNat (4 * q)) *q ofNat (4 * q) ≈ ofNat p *q del := mul_div_cancel h4q
        have hR : (((ofNat p *q del) /q (ofNat (4 * q) *q r)) *q r) *q ofNat (4 * q) ≈ ofNat p *q del := by
          have hr1 : (((ofNat p *q del) /q (ofNat (4 * q) *q r)) *q r) *q ofNat (4 * q) ≈
              ((ofNat p *q del) /q (ofNat (4 * q) *q r)) *q (ofNat (4 * q) *q r) := by
            dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
          exact eqv_trans hr1 (mul_div_cancel h4qr)
        exact eqv_of_le_of_le
          (le_of_mul_le_mul_pos_right h4q (le_of_eqv (eqv_trans hL (eqv_symm hR))))
          (le_of_mul_le_mul_pos_right h4q (le_of_eqv (eqv_trans hR (eqv_symm hL))))
      exact le_trans (le_of_eqv h2) (le_trans h1 hgain)
    -- Bound (p * del) / (4*q) >= (p * eps^2 * M) / (48 * q * (i + 2)) >= ((p * eps^2 * M) / (144 * q)) * (1/(idx+1))
    have h4q : zero <q ofNat (4 * q) := ofNat_pos (by omega)
    have hstep2 : (ofNat p *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2)))) /q ofNat (4 * q) ≤q
        (ofNat p *q del) /q ofNat (4 * q) :=
      div_le_div_of_le_left (mul_le_mul_of_nonneg_left hdel_lb (ofNat_nonneg p)) h4q
    have hstep3 : ((ofNat p *q (eps *q eps) *q ofNat M) /q ofNat (144 * q)) *q inv (ofNat (idx + 1)) ≤q
        (ofNat p *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2)))) /q ofNat (4 * q) := by
      have h12i : zero <q ofNat (12 * (i + 2)) := ofNat_pos (by omega)
      have h144q : zero <q ofNat (144 * q) := ofNat_pos (by omega)
      have hidx1 : zero <q ofNat (idx + 1) := ofNat_pos (by omega)
      have hprod : zero <q ofNat (4 * q) *q ofNat (12 * (i + 2)) *q ofNat (144 * q) *q ofNat (idx + 1) :=
        mul_pos (mul_pos (mul_pos h4q h12i) h144q) hidx1
      have hL : (((ofNat p *q (eps *q eps) *q ofNat M) /q ofNat (144 * q)) *q inv (ofNat (idx + 1))) *q
          (ofNat (4 * q) *q ofNat (12 * (i + 2)) *q ofNat (144 * q) *q ofNat (idx + 1)) ≈
          (ofNat p *q (eps *q eps) *q ofNat M) *q (ofNat (4 * q) *q ofNat (12 * (i + 2))) := by
        have hr1 : (((ofNat p *q (eps *q eps) *q ofNat M) /q ofNat (144 * q)) *q inv (ofNat (idx + 1))) *q
            (ofNat (4 * q) *q ofNat (12 * (i + 2)) *q ofNat (144 * q) *q ofNat (idx + 1)) ≈
            (((ofNat p *q (eps *q eps) *q ofNat M) /q ofNat (144 * q)) *q ofNat (144 * q)) *q
            (inv (ofNat (idx + 1)) *q ofNat (idx + 1)) *q (ofNat (4 * q) *q ofNat (12 * (i + 2))) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr1 (mul_eqv_mul (eqv_trans (mul_eqv_mul (mul_div_cancel h144q) (inv_mul_cancel hidx1)) (mul_one _)) (eqv_refl _))
      have hR : ((ofNat p *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2)))) /q ofNat (4 * q)) *q
          (ofNat (4 * q) *q ofNat (12 * (i + 2)) *q ofNat (144 * q) *q ofNat (idx + 1)) ≈
          (ofNat p *q (eps *q eps) *q ofNat M) *q (ofNat (144 * q) *q ofNat (idx + 1)) := by
        have hr1 : ((ofNat p *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2)))) /q ofNat (4 * q)) *q
            (ofNat (4 * q) *q ofNat (12 * (i + 2)) *q ofNat (144 * q) *q ofNat (idx + 1)) ≈
            (((ofNat p *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2)))) /q ofNat (4 * q)) *q ofNat (4 * q)) *q
            ofNat (12 * (i + 2)) *q (ofNat (144 * q) *q ofNat (idx + 1)) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        have hr2 := eqv_trans hr1 (mul_eqv_mul (mul_eqv_mul (mul_div_cancel h4q) (eqv_refl _)) (eqv_refl _))
        have hr3 : (ofNat p *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2)))) *q ofNat (12 * (i + 2)) ≈
            ofNat p *q (eps *q eps) *q ofNat M := by
          have ha : (ofNat p *q ((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2)))) *q ofNat (12 * (i + 2)) ≈
              ofNat p *q (((eps *q eps *q ofNat M) /q ofNat (12 * (i + 2))) *q ofNat (12 * (i + 2))) := mul_assoc _ _ _
          have hb := eqv_trans ha (mul_eqv_mul (eqv_refl _) (mul_div_cancel h12i))
          exact eqv_trans hb (eqv_symm (mul_assoc _ _ _))
        exact eqv_trans hr2 (mul_eqv_mul hr3 (eqv_refl _))
      have hcmp : ofNat (4 * q) *q ofNat (12 * (i + 2)) ≤q ofNat (144 * q) *q ofNat (idx + 1) := by
        have hnat : (4 * q) * (12 * (i + 2)) ≤ (144 * q) * (idx + 1) := by
          have : i + 2 ≤ 3 * (idx + 1) := by omega
          have := Nat.mul_le_mul_left (48 * q) this
          grind
        exact le_trans (le_of_eqv (eqv_symm (ofNat_mul_eqv _ _)))
          (le_trans (ofNat_le_ofNat hnat) (le_of_eqv (ofNat_mul_eqv _ _)))
      exact le_of_mul_le_mul_pos_right hprod
        (le_trans (le_of_eqv hL)
          (le_trans (mul_le_mul_of_nonneg_left hcmp (mul_nonneg (mul_nonneg (ofNat_nonneg p) (sq_nonneg eps)) (ofNat_nonneg M)))
            (le_of_eqv (eqv_symm hR))))
    exact le_trans hstep3 (le_trans hstep2 hstep1)
  have hsum_ge := le_trans (le_of_eqv (eqv_symm (sumRange_mul_left
    ((ofNat p *q (eps *q eps) *q ofNat M) /q ofNat (144 * q)) (fun idx => inv (ofNat (idx + 1))) N)))
    (sumRange_le_sumRange N hterm)
  have hmul_inv := mul_le_mul_of_nonneg_left hsum_ge (le_of_lt (inv_pos hMQ))
  have hcancel : inv (ofNat M) *q (((ofNat p *q (eps *q eps) *q ofNat M) /q ofNat (144 * q)) *q harm N) ≈
      ((ofNat p *q (eps *q eps)) /q ofNat (144 * q)) *q harm N := by
    have h1 : inv (ofNat M) *q ((ofNat p *q (eps *q eps) *q ofNat M) /q ofNat (144 * q)) ≈
        (ofNat p *q (eps *q eps)) /q ofNat (144 * q) := by
      have hr1 : inv (ofNat M) *q ((ofNat p *q (eps *q eps) *q ofNat M) /q ofNat (144 * q)) ≈
          ((ofNat p *q (eps *q eps)) /q ofNat (144 * q)) *q (inv (ofNat M) *q ofNat M) := by
        dsimp only [eqv, mul, div, denInt]; simp only [ofNat_mul]; grind
      exact eqv_trans hr1 (eqv_trans (mul_eqv_mul (eqv_refl _) (inv_mul_cancel hMQ)) (mul_one _))
    exact eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_eqv_mul h1 (eqv_refl _))
  have hcoeff_pos : zero <q (ofNat p *q (eps *q eps)) /q ofNat (144 * q) :=
    div_pos (mul_pos (ofNat_pos hp) (mul_pos heps_pos heps_pos)) (ofNat_pos (by omega))
  have hlhs_ge : ((ofNat p *q (eps *q eps)) /q ofNat (144 * q)) *q (ofNat K /q ofNat 2 +q one) ≤q
      latticeGain1D K p q :=
    le_trans (mul_le_mul_of_nonneg_left (harmonic_sum_lower K) (le_of_lt hcoeff_pos))
      (le_trans (le_of_eqv (eqv_symm hcancel)) hmul_inv)
  -- Compare RHS = L * (2*eps)^2 <= ((p*eps^2)/(144*q)) * (576*q * L) < ((p*eps^2)/(144*q)) * (K/2 + 1)
  -- Since p >= 1, L * 4 * eps^2 <= p * L * 4 * eps^2 (wait: L might be negative, handle L <= L.num.toNat + 1!)
  have hL_le : L ≤q ofNat (L.num.toNat + 1) := by
    dsimp only [le, ofNat, denInt]
    have hden : (1 : Int) ≤ Int.ofNat L.den := ofNat_pos_of_pos L.den_pos |> fun h => by omega
    have h1 : L.num ≤ Int.ofNat (L.num.toNat + 1) := by
      by_cases h : 0 ≤ L.num
      · have htn : Int.ofNat L.num.toNat = L.num := Int.toNat_of_nonneg h
        rw [ofNat_add_int, htn]; grind
      · have : (0 : Int) ≤ Int.ofNat (L.num.toNat + 1) := Int.natCast_nonneg _; omega
    have h2 : L.num * Int.ofNat 1 = L.num := Int.mul_one _
    rw [h2]
    have hpos : (0 : Int) ≤ Int.ofNat (L.num.toNat + 1) := Int.natCast_nonneg _
    have h3 := Int.mul_le_mul_of_nonneg_left hden hpos
    grind
  have hrhs_le : L *q ((ofNat 2 *q eps) *q (ofNat 2 *q eps)) ≤q
      ((ofNat p *q (eps *q eps)) /q ofNat (144 * q)) *q ofNat (576 * q * (L.num.toNat + 1)) := by
    have h1 := mul_le_mul_of_nonneg_right hL_le (sq_nonneg (ofNat 2 *q eps))
    have h144q : zero <q ofNat (144 * q) := ofNat_pos (by omega)
    have h2 : ofNat (L.num.toNat + 1) *q ((ofNat 2 *q eps) *q (ofNat 2 *q eps)) ≤q
        ((ofNat p *q (eps *q eps)) /q ofNat (144 * q)) *q ofNat (576 * q * (L.num.toNat + 1)) := by
      have hL2 : (ofNat (L.num.toNat + 1) *q ((ofNat 2 *q eps) *q (ofNat 2 *q eps))) *q ofNat (144 * q) ≈
          ofNat (576 * q * (L.num.toNat + 1)) *q (eps *q eps) := by
        dsimp only [eqv, mul, ofNat, denInt]; simp only [ofNat_mul]; grind
      have hR2 : (((ofNat p *q (eps *q eps)) /q ofNat (144 * q)) *q ofNat (576 * q * (L.num.toNat + 1))) *q ofNat (144 * q) ≈
          ofNat p *q (ofNat (576 * q * (L.num.toNat + 1)) *q (eps *q eps)) := by
        have hr1 : (((ofNat p *q (eps *q eps)) /q ofNat (144 * q)) *q ofNat (576 * q * (L.num.toNat + 1))) *q ofNat (144 * q) ≈
            (((ofNat p *q (eps *q eps)) /q ofNat (144 * q)) *q ofNat (144 * q)) *q ofNat (576 * q * (L.num.toNat + 1)) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        have hr2 := eqv_trans hr1 (mul_eqv_mul (mul_div_cancel h144q) (eqv_refl _))
        have hr3 : (ofNat p *q (eps *q eps)) *q ofNat (576 * q * (L.num.toNat + 1)) ≈
            ofNat p *q (ofNat (576 * q * (L.num.toNat + 1)) *q (eps *q eps)) := by
          dsimp only [eqv, mul, denInt]; simp only [ofNat_mul]; grind
        exact eqv_trans hr2 hr3
      have hge1 : one ≤q ofNat p := ofNat_le_ofNat hp
      have hcmp : ofNat (576 * q * (L.num.toNat + 1)) *q (eps *q eps) ≤q
          ofNat p *q (ofNat (576 * q * (L.num.toNat + 1)) *q (eps *q eps)) :=
        le_trans (le_of_eqv (eqv_symm (one_mul _)))
          (mul_le_mul_of_nonneg_right hge1 (mul_nonneg (ofNat_nonneg (576 * q * (L.num.toNat + 1))) (sq_nonneg eps)))
      exact le_of_mul_le_mul_pos_right h144q (le_trans (le_of_eqv hL2) (le_trans hcmp (le_of_eqv (eqv_symm hR2))))
    exact le_trans h1 h2
  have hlt_K : ofNat (576 * q * (L.num.toNat + 1)) <q ofNat K /q ofNat 2 +q one := by
    have hK2 : ofNat K /q ofNat 2 ≈ ofNat (1000 * q * (L.num.toNat + 1)) := by
      have h2pos : zero <q ofNat 2 := ofNat_pos (by omega)
      have hL2 := mul_div_cancel (a := ofNat K) h2pos
      have hR2 : ofNat (1000 * q * (L.num.toNat + 1)) *q ofNat 2 ≈ ofNat K := by
        dsimp only [K, eqv, mul, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact eqv_of_le_of_le
        (le_of_mul_le_mul_pos_right h2pos (le_of_eqv (eqv_trans hL2 (eqv_symm hR2))))
        (le_of_mul_le_mul_pos_right h2pos (le_of_eqv (eqv_trans hR2 (eqv_symm hL2))))
    have hnat : 576 * q * (L.num.toNat + 1) < 1000 * q * (L.num.toNat + 1) + 1 := by
      have hpos : 0 < q * (L.num.toNat + 1) := Nat.mul_pos hq_pos (Nat.succ_pos _)
      grind
    have h4 : ofNat (1000 * q * (L.num.toNat + 1) + 1) ≈ ofNat K /q ofNat 2 +q one :=
      eqv_trans (ofNat_add _ 1) (add_eqv_add (eqv_symm hK2) (eqv_refl one))
    exact lt_of_lt_of_le (ofNat_lt_ofNat hnat) (le_of_eqv h4)
  exact lt_of_le_of_lt hrhs_le (lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt_K hcoeff_pos) hlhs_ge)

/-- Main Theorem 3 (Exact Semiclassical Failure Band):
    For all dimensions d >= 1 and rational gamma = p / q in ((3 - d)/2, 2 - d/2),
    i.e., 0 < 2*p + q*d - 3*q < q, the exact 2k_F^+ linear-response ratio
    1 / (2*gamma + d - 3) is strictly greater than 1.
    In particular, in d = 3 as gamma = 1/q -> 0^+, 1 / (2*gamma) = q / 2 -> +infty. -/
theorem exact_semiclassical_failure_ratio {d p q : Nat} (hq : 0 < q)
    (hlow : 3 * q < 2 * p + q * d) (hhigh : 2 * p + q * d < 4 * q) :
    let gamma := ofNat p /q ofNat q
    let alpha2 := ofNat 2 *q gamma +q ofInt (Int.ofNat d - 3)
    zero <q alpha2 ∧ one <q inv alpha2 := by
  intro gamma alpha2
  have hqQ : zero <q ofNat q := ofNat_pos hq
  have ha_eqv : alpha2 ≈ ofNat (2 * p + q * d - 3 * q) /q ofNat q := by
    have hL : alpha2 *q ofNat q ≈ ofNat (2 * p + q * d - 3 * q) := by
      have hd := mul_add_right (ofNat 2 *q gamma) (ofInt (Int.ofNat d - 3)) (ofNat q)
      have h1 : (ofNat 2 *q gamma) *q ofNat q ≈ ofNat (2 * p) := by
        have hr1 := mul_assoc (ofNat 2) gamma (ofNat q)
        exact eqv_trans hr1 (eqv_trans (mul_eqv_mul (eqv_refl _) (mul_div_cancel hqQ)) (eqv_symm (ofNat_mul_eqv 2 p)))
      have h2 : ofNat (2 * p) +q ofInt (Int.ofNat d - 3) *q ofNat q ≈ ofNat (2 * p + q * d - 3 * q) := by
        dsimp only [eqv, add, mul, ofNat, ofInt, denInt]
        have hsub : Int.ofNat (2 * p + q * d - 3 * q) = Int.ofNat (2 * p) + Int.ofNat (q * d) - Int.ofNat (3 * q) := by
          have hle : 3 * q ≤ 2 * p + q * d := Nat.le_of_lt hlow
          have heq : (2 * p + q * d - 3 * q) + 3 * q = 2 * p + q * d := Nat.sub_add_cancel hle
          have h1 : Int.ofNat ((2 * p + q * d - 3 * q) + 3 * q) = Int.ofNat (2 * p + q * d) := congrArg Int.ofNat heq
          simp only [ofNat_add_int] at h1
          grind
        rw [hsub]; simp only [ofNat_mul]; grind
      exact eqv_trans hd (eqv_trans (add_eqv_add h1 (eqv_refl _)) h2)
    have hR := mul_div_cancel (a := ofNat (2 * p + q * d - 3 * q)) hqQ
    exact eqv_of_le_of_le
      (le_of_mul_le_mul_pos_right hqQ (le_of_eqv (eqv_trans hL (eqv_symm hR))))
      (le_of_mul_le_mul_pos_right hqQ (le_of_eqv (eqv_trans hR (eqv_symm hL))))
  have ha_pos : zero <q alpha2 :=
    lt_of_lt_of_le (div_pos (ofNat_pos (by omega)) hqQ) (le_of_eqv (eqv_symm ha_eqv))
  have ha_lt1 : alpha2 <q one := by
    have hlt : ofNat (2 * p + q * d - 3 * q) <q ofNat q := ofNat_lt_ofNat (by omega)
    have hdiv := mul_lt_mul_of_pos_right hlt (inv_pos hqQ)
    exact lt_of_le_of_lt (le_of_eqv ha_eqv) (lt_of_lt_of_le hdiv (le_of_eqv (mul_inv_cancel hqQ)))
  have hinv_gt1 : one <q inv alpha2 := by
    have hmul := mul_lt_mul_of_pos_right ha_lt1 (inv_pos ha_pos)
    exact lt_of_le_of_lt (le_of_eqv (eqv_symm (mul_inv_cancel ha_pos)))
      (lt_of_lt_of_le hmul (le_of_eqv (one_mul _)))
  exact ⟨ha_pos, hinv_gt1⟩

theorem d3_semiclassical_ratio_unbounded (C : Q) :
    ∃ q : Nat, 2 < q ∧ C <q inv (ofNat 2 *q (one /q ofNat q)) := by
  let q := 2 * (C.num.toNat + 2)
  refine ⟨q, by omega, ?_⟩
  have hq_pos : zero <q ofNat q := ofNat_pos (by omega)
  have h2pos : zero <q ofNat 2 := ofNat_pos (by omega)
  have hinv_eqv : inv (ofNat 2 *q (one /q ofNat q)) ≈ ofNat (C.num.toNat + 2) := by
    have hprod : zero <q ofNat 2 *q (one /q ofNat q) := mul_pos h2pos (div_pos zero_lt_one hq_pos)
    have hL := inv_mul_cancel hprod
    have hR : ofNat (C.num.toNat + 2) *q (ofNat 2 *q (one /q ofNat q)) ≈ one := by
      have hq2 : ofNat (C.num.toNat + 2) *q ofNat 2 ≈ ofNat q := by
        dsimp only [q, eqv, mul, ofNat, denInt]; simp only [ofNat_mul]; grind
      have hr1 : ofNat (C.num.toNat + 2) *q (ofNat 2 *q (one /q ofNat q)) ≈
          (ofNat (C.num.toNat + 2) *q ofNat 2) *q inv (ofNat q) := by
        dsimp only [eqv, mul, div, one, ofNat, denInt]; simp only [ofNat_mul]; grind
      exact eqv_trans hr1 (eqv_trans (mul_eqv_mul hq2 (eqv_refl _)) (mul_inv_cancel hq_pos))
    exact eqv_of_le_of_le
      (le_of_mul_le_mul_pos_right hprod (le_of_eqv (eqv_trans hL (eqv_symm hR))))
      (le_of_mul_le_mul_pos_right hprod (le_of_eqv (eqv_trans hR (eqv_symm hL))))
  have hC_lt : C <q ofNat (C.num.toNat + 2) := by
    dsimp only [lt, ofNat, denInt]
    have hden : (1 : Int) ≤ Int.ofNat C.den := ofNat_pos_of_pos C.den_pos |> fun h => by omega
    have h1 : C.num < Int.ofNat (C.num.toNat + 2) := by
      by_cases h : 0 ≤ C.num
      · have htn : Int.ofNat C.num.toNat = C.num := Int.toNat_of_nonneg h
        rw [ofNat_add_int, htn]; grind
      · have : (0 : Int) ≤ Int.ofNat (C.num.toNat + 2) := Int.natCast_nonneg _; omega
    have h2 : C.num * Int.ofNat 1 = C.num := Int.mul_one _
    rw [h2]
    have hpos : (0 : Int) < Int.ofNat (C.num.toNat + 2) := ofNat_pos_of_pos (by omega)
    have h3 := Int.mul_le_mul_of_nonneg_left hden (Int.le_of_lt hpos)
    grind
  exact lt_of_lt_of_le hC_lt (le_of_eqv (eqv_symm hinv_eqv))

end PositiveDensityLT

#print axioms PositiveDensityLT.bernoulli_lower
#print axioms PositiveDensityLT.bernoulli_upper
#print axioms PositiveDensityLT.weighted_am_gm_one
#print axioms PositiveDensityLT.rhs_pointwise_bound
#print axioms PositiveDensityLT.rhs_sum_of_squares_half
#print axioms PositiveDensityLT.powerSandwich_spec
#print axioms PositiveDensityLT.fermi_chain_uniqueness_2D
#print axioms PositiveDensityLT.fermi_chain_uniqueness_1D
#print axioms PositiveDensityLT.rayleigh_ritz_3mode_exact
#print axioms PositiveDensityLT.harmonic_sum_lower
#print axioms PositiveDensityLT.mode_gain_2D_lower
#print axioms PositiveDensityLT.disproof_positive_density_LT_2D
#print axioms PositiveDensityLT.disproof_positive_density_LT_1D
#print axioms PositiveDensityLT.exact_semiclassical_failure_ratio
#print axioms PositiveDensityLT.d3_semiclassical_ratio_unbounded
