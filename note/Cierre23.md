# Revisión 23 · Dos bordes de la tarifa baja y testigos de altura acotada

## Lo que se comprobó

La parte inicial de [Closure21](../Lean/Closure21.lean) separa cuatro obligaciones. [EdgeFinal23](../Lean/EdgeFinal23.lean) contiene las dos primeras con sus cuantificadores originales. Para cada uno de los 504 grupos, los costes de fila son menores o iguales a los cinco techos de fila, y los de columna son menores o iguales a los 28 techos de columna. Son 2 520 y 14 112 desigualdades.

El [registro](../logs/edges23.log) incluye las firmas, las dependencias axiomáticas y los módulos que se volvieron a comprobar con LeanChecker. Los 14 bloques de datos se compilaron con el kernel de Lean 4.28.0. La segunda pasada con LeanChecker incluyó el bloque 00 y los módulos de definición, comparación y ensamblaje indicados en el registro. Los axiomas transitivos de **lowRows** y **lowCols** son los tres habituales de Mathlib.

La verificación del enlace geométrico se hizo **en aislamiento**. [edge_defs23.py](../checks/edge_defs23.py) copia las declaraciones pertinentes directamente de los archivos originales, incluidos los lemas auxiliares que necesita el enlace. En la copia temporal de EdgeBound23 se sustituye la importación de LowEdges21 por estas declaraciones, sin agregar axiomas. Se mantienen los datos de CornerData21 y Packed17, así como las operaciones de AxisMax17 y Cache17. La comprobación aislada no recompila toda la cadena histórica de importaciones.

## Cómo se pagan los bordes

En [EdgeBound23](../Lean/EdgeBound23.lean) cada sumando se acota sobre la lista de celdas activas. Se conserva el término inicial, con el exceso positivo de la puntuación sobre uno, y se suman los términos de fila, columna o bloque aplicables. Si el peso de cada celda es a lo sumo $cm$, el máximo entre el incremento ordinario de longitud $t-1$ y el incremento de longitud $t$ restringido a las celdas alcanzables es a lo sumo $cmt$. Podemos usar $m=4$ en las filas y $m=16$ en las columnas tras separar los factores uniformes.

Los lemas **row_dom** y **col_dom** trasladan esta cota a los máximos en cada dirección. Las proyecciones conservan los coeficientes de cada eje y el término conjunto en la fila. En la columna $u=1$ aparece un factor horizontal 4 en lugar de 2 y se duplica también el denominador. **col_layer** justifica la cancelación de ese 2 en el techo entero. El redondeo se hace en cada capa antes de sumar. Se suman ocho capas por fila y once por columna.

En [EdgeCore23](../Lean/EdgeCore23.lean) el mayorante queda expresado con naturales, listas finitas y proyecciones. Cada bloque prueba la igualdad del mayorante y las entradas de los bancos mediante reducción del kernel. [EdgePass23](../Lean/EdgePass23.lean) comprueba que la concatenación de las listas coincide exactamente con la enumeración por máscara y que tiene longitud 504. **groups_eq** enlaza la enumeración con la original. La igualdad se refiere al mayorante. El resultado para el coste geométrico original es una desigualdad.

## Qué queda para el rango

[Closure23](../Lean/Closure23.lean) propone ensamblar las dos pruebas con los dos campos restantes de **Initial23** para obtener **Initial21**. Este archivo aún requiere compilación con el árbol completo. La reducción de la revisión 21 continúa siendo condicional.

| Campo pendiente | Contenido |
| --- | --- |
| Initial23.common | 200 262 comparaciones con una marca común |
| Initial23.columns | 878 094 comparaciones para las doce capas independientes con $v=0$ |
| Later21.middle | 21 000 comparaciones intermedias |
| Later21.ordinary | 253 988 posiciones ordinarias |
| Later21.secondary | 199 920 posiciones secundarias |

Los recuentos describen tareas de distinta complejidad. [Envelope23](Envelope23.md) reduce el trabajo interior de la segunda fila. Quedan la especialización al perfil, las sumas, los máximos entre marcas y el redondeo contra los presupuestos. Debe conservarse la dependencia entre capas en las posiciones de marca común.

La [condición de tres cofactores](Triple23.md) sigue otra vía. Impone tres grupos simultáneos de cuatro módulos y da alturas finitas para los doce testigos. Tiene [aritmética certificada](TripleKernel23.md) y un argumento probabilístico escrito. Queda por demostrar que las configuraciones requeridas son imposibles o hacerlas incompatibles con otra condición necesaria.

## Reproducción

Con la versión del proyecto de Lean y las dependencias de Mathlib disponibles, desde la raíz se puede repetir la comprobación aislada en un directorio temporal.

~~~sh
cd Lean
lake env bash ../checks/edges23.sh isolated
~~~

Con los módulos de la revisión 21 ya compilados, el modo completo importa LowEdges21 y compila también Closure23. Para solicitar una segunda pasada con LeanChecker en todos los módulos del script se puede fijar REPLAY=1.

~~~sh
cd Lean
REPLAY=1 lake env bash ../checks/edges23.sh full
~~~

Los procedimientos de las otras dos partes están en [Envelope23](Envelope23.md), [Triple23](Triple23.md) y [TripleKernel23](TripleKernel23.md).
