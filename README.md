# Erdős 7 · Cota propuesta de diez primos

**Borrador para auditoría independiente, 29 de diciembre de 2026.** Sean clases de congruencia que cubren todos los enteros, en número finito, con módulos impares, mayores que uno y distintos por pares. El objetivo es probar que su mínimo común múltiplo Q satisface ω(Q) ≥ 10. Las alturas de los primos son arbitrarias. Sigue abierto el caso general de las coberturas impares con diez o más primos.

La prueba propuesta consta de la nota en PDF y los cálculos exactos de `exact/`. En `Lean/` hay una formalización **parcial**. La afirmación final del kernel, `OddCoverAudit.rank_ten_of_realization`, requiere explícitamente `OddCoverMixed.CoversLayouts OddCoverAudit.rows`. El paquete no contiene una prueba de esa hipótesis. La comprobación externa y el control formal de las cifras tienen alcances diferentes.

## Reproducción

Descomprimir en un directorio nuevo. Desde la raíz, antes de modificar o regenerar archivos, se puede comprobar su integridad.

```sh
sha256sum -c SHA256SUMS
```

### Control rápido de los datos finales

Con Python 3 estándar, ejecutar `cd exact && python3 bounds.py && cd ..`. El programa recorre los enteros guardados y exige exactamente las 868 claves de la última subdivisión. El mayor cociente entre los exportados, antes de redondear hacia arriba, es 9 120 124 813 / 9 120 125 000. Para verificar cómo se calcularon esos enteros hay que ejecutar la reproducción completa. La orden `python3 checks/negative.py` comprueba además que el control rápido rechaza un coste inflado, una reserva nula y una rama duplicada en lugar de otra. Usa copias temporales.

### 1. Verificación aritmética externa

Entorno utilizado en Linux x86_64 con Python 3.12, NumPy 2.3.5, g++ con C++17 y Bash. Usar enteros de 64 bits para NumPy. Las bibliotecas locales se compilan de nuevo. No se necesitan optimizadores. Las aserciones de Python son parte del verificador y deben estar activas.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install numpy==2.3.5
JOBS=4 bash exact/replay.sh
sha256sum -c SHA256SUMS
```

La segunda comprobación permite detectar si cambió algún archivo de datos al regenerarlo. Los registros de la ejecución local están en `logs/`. La salida de tareas paralelas puede imprimirse en otro orden. Si se usa `tee`, activar previamente `set -o pipefail`.

| Componente | Comprobación |
|---|---|
| `audit_prices12.py` | Segundo cálculo racional de los precios, de su normalización y de la proporcionalidad entre estratos. |
| `initial.py`, `reduce.py` | Seis cuadrículas, órbitas de las marcas y coincidencia de las 1 903 claves de la segunda fase. Recorren 1 900 ramas ordinarias y dos con proyecciones. Se separa la clave (29,2,207,47) para el cálculo final. |
| `finish12.py` | Las 868 familias de la última clave, con las posiciones de 135, 225 y, donde hace falta, las cuatro marcas de 49. La salida correcta incluye `unresolved []`. |
| `first_tables.py`, `replay_table.py` | Repiten los cálculos y exportan 12 + 18 + 1 900 + 89 filas. Cuando se agrupan casos con reservas distintas se escoge, en cada vértice, el mayor cociente por productos cruzados. Se admiten cambios de escala positivos por vértice. |
| `cruce_final.py`, `cruce12.py`, `peak_audit.py` | Controles por una segunda implementación de las capas y de la maximización. Comparten entradas, geometría y precios. Los tres vértices críticos se recalculan sin usar C++ para las cotas. Son controles puntuales. |
| `emit.py --check`, `assemble.py --check` | Verifican que los datos regenerados y el ensamblaje coinciden con los archivos Lean distribuidos. |

El perfil empleado en la prueba acaba en 29. Una comprobación auxiliar en `cruce_final.py` usa 37 como control. La lista de formas, las simetrías y la primera cota están en `soporte.py` y `capas.cpp`. Los cálculos de precios usan `verified_prices.grouped`. Los motores `rigor.py`, `pre.cpp` y `multirow.cpp` cubren los casos ordinarios. En la rama de 135 y 225 se usan `clipped.py`, `pre12.cpp` y `multirow12.cpp`, que recortan la masa de las dos primeras capas horizontales.

### 2. Reproducción en Lean

El proyecto fija Lean 4.28.0 y Mathlib en `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. En un sistema con elan y acceso a los repositorios y al caché de Mathlib, ejecutar desde la raíz del paquete:

```sh
cd Lean
lake update
lake exe cache get
lake env bash check_all.sh
```

En la auditoría local se usó esta versión con Mathlib ya disponible en LEAN_PATH. Se compiló por grupos, con reutilización de módulos previamente compilados cuyas fuentes coincidían byte a byte. Debido al uso de memoria interrumpimos dos repeticiones parciales en paralelo. Los registros kernel.log y analytic.log muestran esas ejecuciones parciales. No se ha ensayado el arranque con Lake en una máquina nueva. No se distribuyen binarios. El script `batch.sh` por sí solo recorre los primeros módulos. `check_all.sh` añade los demás, incluidas las ocho tablas y `Audit12.lean`. Se pueden ignorar los avisos de argumentos simp redundantes.

Una comprobación adicional después de la compilación es `lake env bash ../checks/replay.sh` desde Lean. Lee los 45 módulos, importa sólo las dependencias externas y usa el comprobador de Lean 4.28.0 para volver a comprobar las declaraciones de los módulos locales en un entorno común. El archivo de control `checks/Replay.lean` es un programa de entrada y salida que usa la API de LeanChecker. Ningún archivo de demostración importa ese programa. La ejecución registrada en `logs/replay.log` terminó con éxito y comprobó 1 192 declaraciones seguras de 45 módulos. Como en LeanChecker, las declaraciones marcadas como inseguras o parciales quedan fuera del recuento. Esta repetición no vuelve a demostrar Mathlib desde sus axiomas y no elimina la hipótesis matemática pendiente.

## Cómo leer los certificados

El índice de una celda o posición empieza en cero. En `leaves.csv`, un −1 significa que esa marca no se necesita. La columna discount igual a uno indica una reevaluación con el descuento espacial adicional de 49. La reserva se mide en unidades de 1/120 000. El coste se mide en unidades de 1/10⁹. Para cada uno de los 140 vértices se debe cumplir

```text
120000 * coste < 1000000000 * reserva
```

Los archivos de tablas JSONL contienen por fila una clave, un vector de 140 costes y otro de 140 reservas. `Word12.lean` extrae cada par de un entero en base 2⁸⁰. Los 48 bits inferiores del dígito contienen el coste y los 32 restantes la reserva. `OddCoverAudit.count` cuenta las comparaciones. `OddCoverAudit.strict` demuestra la desigualdad para cada índice en cada fila. El cálculo se hace con `decide +kernel`.

| Máximo redondeado hacia arriba | Parámetros | Vértice | Coste | Reserva |
|---|---|---:|---:|---:|
| 0,999999980 | forma 3, ξ₇ = 187, v₀ = 49 | 39 | 9 120 124 813 | 1 094 415 |
| 0,999999610 | forma 2, ξ₇ = 207, v₀ = 47, celdas 3 y 11, ξ₄₉ = 263 | 15 | 10 368 279 288 | 1 244 194 |
| 0,999999610 | mismo caso con celdas 3 y 14, ξ₄₉ = 235 | 15 | 10 368 279 288 | 1 244 194 |

## Obligaciones restantes en Lean

1. En `Bridge11.lean` se formaliza la reducción desde las congruencias a las nueve coordenadas mínimas. En `Plane12.lean`, el lema `plane_bound` parte de una cobertura real de palabras y un conjunto preparado U. Aún falta construir de forma uniforme U, sus seis formas normales, las marcas, ponderaciones y posiciones observadas.
2. Probar que el coste de `Mix.bill` queda mayorado para toda disposición por los precios y las capas correspondientes. Se dispone de lemas sobre masa, comparación anidada, descuento en 7, reparto, interpolación y pérdida por cajas mixtas. Falta conectarlos con la generación y agrupación concreta de los precios y las dos maximizaciones.
3. Certificar que los casos elegidos son exhaustivos en Lean y que los enteros codificados acotan los costes y las reservas con la escala de cada caso. Hoy estos enlaces se argumentan en la nota y se implementan en Python/C++. Aparecen como obligaciones `upper`, `lower` y `belongs` dentro de `Realization` en `FromRows12.lean`.

Los resultados auxiliares de módulos obligatorios y residuos privados tienen hipótesis propias. No se usan para cerrar la última rama. La implementación no depende de que se haya validado una cota previa de nueve primos.

## Archivos

La nota de ocho páginas se encuentra en `note/Erdos7_rango10.pdf`. El suplemento `note/Detalle.md` detalla la comparación de indicadores, la agrupación por estratos, los subpesos en las celdas y los cambios de escala por vértice. El archivo `note/render.py` es opcional y reproduce la maquetación con las fuentes locales Lora, Inter y DejaVu, ReportLab, PyMuPDF y Matplotlib. La prueba aritmética y la formalización no dependen del programa de maquetación.
