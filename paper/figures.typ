// Coordinates are in points, measured from the top left of each drawing.
#let ink = rgb("19394c")
#let blue = rgb("006975")
#let rust = rgb("a3431f")
#let muted = rgb("4a5d67")
#let faint = rgb("c6d3d8")
#let guide = 0.45pt + faint
#let axis = 0.7pt + muted
#let dashed = (paint: muted, thickness: 0.6pt, dash: "dashed")

#let panel(w, h, draw) = block(width: w * 1pt, height: h * 1pt, breakable: false, above: 0pt, below: 0pt, draw())
#let point(x, y) = (x * 1pt, y * 1pt)
#let at(x, y, item) = place(top + left, dx: x * 1pt, dy: y * 1pt, item)
#let segment(x, y, u, v, stroke: guide) = at(0, 0, line(start: point(x, y), end: point(u, v), stroke: stroke))
#let tile(x, y, w, h, fill, stroke: none) = at(x, y, rect(width: w * 1pt, height: h * 1pt, fill: fill, stroke: stroke))
#let disc(x, y, r, color) = at(x - r, y - r, circle(radius: r * 1pt, fill: color))
#let mark(x, y, r, color) = tile(x - r, y - r, 2 * r, 2 * r, color)
#let note(x, y, body, width: 40, color: ink, size: 9pt) = at(x - width / 2, y - 7,
  block(width: width * 1pt, height: 14pt, above: 0pt, below: 0pt,
    align(horizon + center, text(size: size, fill: color, body))))

// s(2^m)/log(2^m) for the two sets in the problem. Plot only integer samples.
#let prefixes() = panel(236, 119, () => {
  let x(m) = 24 + 3.3 * (m - 4)
  let y(t) = 100 - 41 * t
  for t in (0, 0.5, 1, 1.5, 2) {
    segment(21, y(t), 225, y(t), stroke: if t == 0 { axis } else { guide })
    note(10, y(t), str(t), width: 18, size: 8pt, color: muted)
  }
  for m in (4, 16, 32, 48, 64) {
    segment(x(m), 100, x(m), 103, stroke: axis)
    note(x(m), 111, str(m), width: 15, size: 8.5pt)
  }
  note(234, 111, $m$, width: 9)
  note(49, 6, $s(2^m) \/ log(2^m)$, width: 85)
  segment(21, y(1 / calc.ln(2)), 225, y(1 / calc.ln(2)), stroke: dashed)
  for m in range(4, 65) {
    let denom = m * calc.ln(2)
    disc(x(m), y((m + 1) / denom), 1.22, blue)
    mark(x(m), y((calc.floor(calc.sqrt(m)) + 1) / denom), 1.12, rust)
  }
  note(165, 28, [Powers of two], color: blue, width: 86)
  note(159, 77, [Square exponents], color: rust, width: 92)
  note(69, 50, $1 \/ log 2$, color: muted, width: 48, size: 8.5pt)
})

#let prefix = (2, 5, 8, 9)
#let q = 10
#let partners = prefix.map(x => 2 * q - x)
#let reflection() = panel(236, 100, () => {
  let x(t) = 8 + 11 * t
  segment(x(0), 74, x(2 * q), 74, stroke: axis)
  for i in range(2 * q + 1) { segment(x(i), 71.8, x(i), 76.2, stroke: axis) }
  segment(x(q), 14, x(q), 74, stroke: dashed)
  for (i, a) in prefix.enumerate() {
    let b = partners.at(i)
    let h = 74 - 9 * (q - a)
    at(0, 0, curve(stroke: 1.05pt + ink,
      curve.move(point(x(a), 74)), curve.cubic(point(x(a), h), point(x(b), h), point(x(b), 74))))
    disc(x(a), 74, 3.35, blue)
    mark(x(b), 74, 3, rust)
    note(x(a), 87, str(a), color: blue, width: 11, size: 9.5pt)
    note(x(b), 87, str(b), color: rust, width: 11, size: 9.5pt)
  }
  note(x(q), 87, str(q), color: muted, width: 11, size: 8.5pt)
  note(x(q), 6, $q$, width: 14, color: muted)
  note(32, 11, [Original], width: 53, color: blue)
  note(204, 11, [Reflected], width: 56, color: rust)
})

// All digit pairs with sum congruent to 3, with no incoming carry.
#let carries() = panel(236, 148, () => {
  let x(a) = 22 + 12 * a
  let y(b) = 125 - 12 * b
  segment(16, 11, 16, 131, stroke: axis)
  segment(16, 131, 136, 131, stroke: axis)
  segment(x(4.5), 11, x(4.5), 131, stroke: dashed)
  segment(16, y(4.5), 136, y(4.5), stroke: dashed)
  note(16, 4, $y$, width: 12)
  note(144, 131, $x$, width: 12)
  for i in range(10) {
    note(x(i), 140, str(i), width: 10, size: 8pt)
    note(8, y(i), str(i), width: 10, size: 8pt)
    for j in range(10) {
      if i + j == 3 { disc(x(i), y(j), 3.15, blue) }
      else if i + j == 13 { mark(x(i), y(j), 2.9, rust) }
      else { disc(x(i), y(j), 0.95, faint) }
    }
  }
  for (total, count, h, c) in ((3, 4, 94, blue), (13, 6, 32, rust)) {
    if total == 3 { disc(160, h, 3.15, c) } else { mark(160, h, 2.9, c) }
    note(197, h, $x+y=#total$, color: c, size: 10pt, width: 67)
    note(193, h + 15, [#count pairs, carry #int(total > 9)], width: 84)
  }
})

#let affected() = panel(236, 75, () => {
  let mask = prefix
  note(17, 12, $x$, width: 28)
  note(17, 32, $10-x$, width: 32)
  note(17, 58, [Lost], width: 33)
  segment(35, 45, 233, 45, stroke: axis)
  for i in range(11) {
    let x = 44 + 18 * i
    for (j, t) in (i, 10 - i).enumerate() {
      let y = 12 + j * 20
      let hit = t in mask
      tile(x - 8, y - 8, 16, 16, if hit { blue } else { rgb("edf2f4") })
      note(x, y, str(t), color: if hit { white } else { ink }, width: 16, size: 9.5pt)
    }
    if i in mask or 10 - i in mask { note(x, 58, $times$, width: 15, color: rust, size: 12pt) }
    else { disc(x, 58, 1.1, faint) }
  }
})

// S = powers of two. Inside the kth block, log₂(x/q_k) = log₂(2 - 2⁻ⁱ).
// Each strip is one octave wide; the breaks omit the intervening octaves.
#let blocks() = panel(236, 112, () => {
  let y(t) = 73 - 20 * t
  let level = 2 / calc.ln(2)
  for t in (0, 1, 2) {
    note(8, y(t), str(t), width: 9, size: 8pt, color: muted)
    if t > 0 { segment(16, y(t), 222, y(t)) }
  }
  segment(16, y(level), 222, y(level), stroke: dashed)
  note(35, 6, $2 \/ log 2$, width: 42, size: 8.5pt, color: muted)
  note(164, 6, [Guaranteed count $\/ log n$], width: 115, size: 8.5pt, color: rust)
  for (k, m) in (2, 32, calc.pow(2, 36)).enumerate() {
    let a = 24 + 70 * k
    let b = a + 40
    let top = y((2 * m + 1) / ((m + 1) * calc.ln(2)))
    segment(a - 8, 73, b + 12, 73, stroke: axis)
    for t in (a, b) { segment(t, 73, t, 76, stroke: axis) }
    segment(b, 73, b, top, stroke: 1.35pt + rust)
    mark(b, top, 2.5, rust)
    note(a, 85, if k == 2 { $m_2$ } else { str(m) }, width: 21, size: 8.5pt)
    note(b, 85, if k == 2 { $m_2+1$ } else { str(m + 1) }, width: 33, size: 8.5pt)
    tile(a, 97, b - a, 9, rgb("d9ecec"))
    for i in range(calc.min(m + 1, 9)) {
      let x = a + 40 * calc.log(2 - calc.pow(0.5, i), base: 2)
      segment(x, 97, x, 106, stroke: 1.15pt + blue)
    }
    for dx in (13, 16) { segment(b + dx, 76, b + dx + 3, 70, stroke: axis) }
  }
  note(8, 101, $R$, width: 12, size: 10pt, color: blue)
  note(221, 100, $dots.h$, width: 17, color: blue)
  note(220, 62, $log_2 n$, width: 31, size: 8pt)
})

// One box per place, not per bit. The narrow band below a place is its filler.
#let layouts() = panel(480, 85, () => {
  let x(i) = 77 + 8 * i
  let row(y, groups) = {
    let i = 0
    for (count, c, label, filled) in groups {
      let left = x(i)
      for j in range(count) {
        tile(x(i), y, 7.1, if filled { 7 } else { 11 }, c)
        if filled { tile(x(i), y + 7, 7.1, 4, rgb("9caaaf")) }
        i += 1
      }
      if label != none {
        note((left + x(i)) / 2, y - 9, label, width: 120, size: 9pt, color: c)
      }
    }
  }
  note(35, 18, [Fang · 49], width: 68, size: 10pt)
  row(14, ((16, rust, [16 class indices], false), (1, muted, none, false),
    (32, blue, [32 coordinates], true)))
  note(x(16) + 3.5, 5, [Buffer], size: 8.5pt, color: muted)
  note(35, 60, [Here · 48], width: 68, size: 10pt)
  row(55, ((32, blue, [32 coordinates], true), (16, rust, [16 class indices], true)))
  note(115, 77, [Low places], width: 78, color: muted, size: 8.5pt)
  note(424, 77, [High places], width: 78, color: muted, size: 8.5pt)
  segment(153, 77, 384, 77, stroke: axis)
  for dy in (-2.5, 2.5) { segment(384, 77, 379, 77 + dy, stroke: axis) }
})

// Classify a pair by its later stage, then by the distance to the earlier one.
#let stage-pairs() = panel(241, 134, () => {
  let stages = ([$x<X_(j-2)$], $I_(j-2)$, $I_(j-1)$, $I_j$)
  for i in range(4) {
    note(69 + 48 * i, 124, stages.at(i), width: 48, size: 9pt)
    note(21, 14 + 28 * (3 - i), if i == 0 { $y<X_(j-2)$ } else { stages.at(i) }, width: 42, size: 9pt)
    for k in range(4) {
      let x = 46 + 48 * i
      let y = 1 + 28 * (3 - k)
      let (name, fill, color) = if calc.max(i, k) < 2 { ([–], rgb("f2f4f4"), muted) }
        else if i == k { ([Same], blue, white) }
        else if calc.abs(i - k) == 1 { ([Near], rgb("cce4e4"), ink) }
        else { ([Far], rgb("f7e5d9"), rust) }
      tile(x, y, 46, 26, fill)
      note(x + 23, y + 13, name, size: 9.5pt, color: color)
    }
  }
})

// u_{k+1} / u_k = (2k+1)/(2k+2). The plotted weights sum to one.
#let endpoints() = panel(480, 195, () => {
  let n = 64
  let u = (1.0,)
  for k in range(n) { u.push(u.last() * (2 * k + 1) / (2 * k + 2)) }
  let x(k) = 32 + 6.7 * k
  let y(v) = 168 - v * 1700
  let width = x(8) - x(0)
  for start in (0, 57) { tile(x(start) - 3.35, 32, width, 136, rgb("fbefe7")) }
  for j in range(5) {
    let t = j / 50
    segment(28.65, y(t), x(n) + 3.35, y(t), stroke: if j == 0 { axis } else { guide })
    note(13, y(t), str(t), width: 24, size: 8.5pt)
  }
  for k in range(n + 1) {
    let w = u.at(k) * u.at(n - k)
    let c = if k < 8 or k > 56 { rust } else { blue }
    segment(x(k), y(0), x(k), y(w), stroke: 1.25pt + c)
    disc(x(k), y(w), 1.65, c)
    if calc.rem(k, 8) == 0 { note(x(k), 180, str(k), width: 18) }
  }
  note(475, 180, $k$, width: 10)
  note(56, 20, $k<8$, color: rust)
  note(246, 20, $8≤k≤56$, width: 76, color: blue, size: 10pt)
  note(437, 20, $k>56$, color: rust)
  note(246, 70, $u_k u_(64-k)$, width: 100, size: 11pt)
})
