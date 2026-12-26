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

#let prefix = (1, 4, 8)
#let q = 10
#let partners = prefix.map(x => 2 * q - x)
#let reflection() = panel(236, 100, () => {
  let x(t) = 8 + 11 * t
  segment(x(0), 74, x(2 * q), 74, stroke: axis)
  for i in range(2 * q + 1) { segment(x(i), 71.8, x(i), 76.2, stroke: axis) }
  segment(x(q), 4, x(q), 74, stroke: dashed)
  for (i, a) in prefix.enumerate() {
    let b = partners.at(i)
    let h = 74 - 9 * (q - a)
    at(0, 0, curve(stroke: 1.05pt + ink,
      curve.move(point(x(a), 74)), curve.cubic(point(x(a), h), point(x(b), h), point(x(b), 74))))
    disc(x(a), 74, 3.35, blue)
    mark(x(b), 74, 3, rust)
    note(x(a), 87, str(a), color: blue, width: 15, size: 10pt)
    note(x(b), 87, str(b), color: rust, width: 15, size: 10pt)
  }
  note(x(q), 88, $q=10$, color: muted, width: 28, size: 8.5pt)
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
  let mask = (2, 5, 8, 9)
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

// Enumerate ordered pairs, including the diagonal, rather than entering bar heights.
#let counts(xs) = range(4 * q + 1).map(n => xs.filter(a => (n - a) in xs).len())
#let sum-profile() = panel(480, 159, () => {
  let left = counts(prefix)
  let right = counts(partners)
  let both = counts(prefix + partners)
  let x(n) = 29 + 10.9 * n
  let y(r) = 136 - 17.4 * r
  let striped(cx, top, bottom) = {
    tile(cx - 3.8, top, 7.6, bottom - top, rust)
    for i in range(3, calc.floor(bottom - top), step: 4) {
      segment(cx - 3.8, top + i, cx + 3.8, top + i, stroke: 0.75pt + white)
    }
  }
  for r in (0, 2, 4, 6) {
    segment(23, y(r), 470, y(r), stroke: if r == 0 { axis } else { guide })
    note(13, y(r), str(r), width: 15)
  }
  for (n, total) in both.enumerate() {
    let same = left.at(n) + right.at(n)
    if same > 0 { tile(x(n) - 3.8, y(same), 7.6, y(0) - y(same), blue) }
    if total > same { striped(x(n), y(total), y(same)) }
    if calc.rem(n, 5) == 0 {
      segment(x(n), 136, x(n), 139, stroke: axis)
      note(x(n), 148, str(n), width: 19)
    }
  }
  note(79, 10, [Ordered representations], width: 125, size: 10pt)
  mark(276, 10, 3.3, blue)
  note(317, 10, [Same side], width: 68, size: 9.5pt)
  striped(371, 6, 14)
  note(424, 10, [Opposite sides], width: 90, size: 9.5pt)
  note(474, 148, $n$, width: 10)
  segment(x(20) + 7, y(6) + 5, x(20) + 23, y(6) + 5, stroke: 0.75pt + rust)
  note(x(20) + 83, y(6) + 5, [Six ways to make 20], width: 116, color: rust, size: 10pt)
})

#let words() = panel(480, 111, () => {
  let bits = ((1,), (0, 1), (1, 1, 0), (0, 0, 1, 0))
  let names = ([$2$], [$256$], [$2^27$], [$2^64$])
  let starts = (102, 182, 281, 406)
  note(39, 12, [Start], width: 70, color: muted)
  note(39, 43, [Any word], width: 73, size: 10pt)
  note(39, 74, [Code for $T$], width: 74, size: 10pt)
  segment(4, 25, 476, 25)
  for (k, word) in bits.enumerate() {
    let cx = starts.at(k)
    note(cx, 12, names.at(k), size: 10.5pt)
    for (i, b) in word.enumerate() {
      let x = cx + 23 * (i - k / 2)
      for (j, digit) in (b, word.first()).enumerate() {
        let y = 43 + 31 * j
        let one = digit == 1
        tile(x - 10, y - 10, 20, 20, if one { blue } else { white }, stroke: 0.7pt + blue)
        note(x, y, str(digit), width: 19, size: 11pt, color: if one { white } else { blue })
      }
      if i == 0 {
        segment(x, 87, x, 94, stroke: 0.9pt + rust)
        note(x, 101, $k=#k$, width: 35, color: rust)
      }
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
