"""figures.py: draw the paper's figures from the model itself, as TikZ, into ../paper/gen/.

usage: python3 figures.py
"""
import os

from picobot import all_perfect_mazes, corner, run

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "paper", "gen")


def tikz_shape(shape, x0=0.0, size=0.5, shade=None, marks=None, label=None):
    """One shape as TikZ commands. shade(cell) -> a colour mix or None; marks: {cell: text}."""
    home = corner(shape)
    rows, cols = home[0] + 1, home[1] + 1
    out = []
    for r in range(rows):
        for c in range(cols):
            x, y = x0 + c * size, -(r * size)
            if (r, c) in shape:
                fill = shade((r, c)) if shade else "white"
                out.append(f"\\fill[{fill}] ({x:.2f},{y:.2f}) rectangle ++({size},-{size});")
            else:
                out.append(f"\\fill[black!72] ({x:.2f},{y:.2f}) rectangle ++({size},-{size});")
    out.append(f"\\draw[black!72, line width=1.2pt] ({x0 - 0.02:.2f},0.02) rectangle ++({cols * size + 0.04:.2f},-{rows * size + 0.04:.2f});")
    hx, hy = x0 + home[1] * size, -(home[0] * size)
    out.append(f"\\draw[teal!60!black, line width=1.1pt] ({hx + 0.07:.2f},{hy - 0.07:.2f}) rectangle ++({size - 0.14:.2f},-{size - 0.14:.2f});")
    for (r, c), text in (marks or {}).items():
        out.append(f"\\node[font=\\scriptsize] at ({x0 + (c + 0.5) * size:.2f},{-(r + 0.5) * size:.2f}) {{{text}}};")
    if label:
        out.append(f"\\node[font=\\small, anchor=north] at ({x0 + cols * size / 2:.2f},{-rows * size - 0.08:.2f}) {{{label}}};")
    return out


def write(name, lines):
    with open(os.path.join(OUT, name), "w") as f:
        f.write("\\begin{tikzpicture}\n" + "\n".join(lines) + "\n\\end{tikzpicture}\n")


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    # Figure 1: the four perfect mazes on 2 x 2 rooms
    mazes = all_perfect_mazes(2)
    lines = []
    for i, m in enumerate(mazes):
        lines += tikz_shape(m, x0=i * 2.3, size=0.55, label=f"maze {i + 1}")
    write("fig-four-mazes.tex", lines)
    # where one program takes the top-left Picobot of each, letter by letter (for the text)
    program = "NNEESWWSSEE"
    with open(os.path.join(OUT, "trace.tex"), "w") as f:
        for i, m in enumerate(mazes):
            cell, path = (0, 0), []
            for letter in program:
                new = run(m, cell, letter)
                path.append("\\cdot" if new == cell else letter)
                cell = new
            assert cell == corner(m)
            f.write(f"% maze {i + 1}: {' '.join(path)}\n")
        f.write("\\newcommand{\\TraceRows}{%\n")
        for i, m in enumerate(mazes):
            cell, cells = (0, 0), []
            for letter in program:
                new = run(m, cell, letter)
                cells.append("$\\cdot$" if new == cell else f"\\texttt{{{letter}}}")
                cell = new
            f.write(f"maze {i + 1} & " + " & ".join(cells) + " \\\\\n")
        f.write("}\n")
    # Figure 2: one 3 x 3-room maze with every open cell shaded by row + column
    m = all_perfect_mazes(3)[52]
    top = corner(m)[0] + corner(m)[1]
    shade = lambda cell: f"teal!{int(8 + 70 * (cell[0] + cell[1]) / top)}"
    marks = {cell: str(cell[0] + cell[1]) for cell in m}
    write("fig-row-plus-column.tex", tikz_shape(m, size=0.62, shade=shade, marks=marks))
    print("figures written to", os.path.normpath(OUT))
