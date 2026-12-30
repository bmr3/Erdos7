# Geometría formal de las dos coordenadas iniciales

Las alturas auxiliares son $a+3$ en 3 y $b+2$ en 5. Escribimos $N=3^a5^b$. El plano completo tiene $675N$ puntos y cada celda de residuos módulo 9 y módulo 5 contiene $15N$. Estas cantidades se usan para todas las alturas que dominan los exponentes de la tabla. Los lemas no suponen cobertura.

## Área libre sin normalizar

El conjunto `OddCoverMixed.cleared` consta de los puntos en que no se activa ninguna clase apoyada sólo en 3 y 5. Es un conjunto preparado en cualquiera de las tres etapas. La suma geométrica de las áreas de estas clases es estrictamente inferior a $(15/8-1)675N$. El término restado corresponde al vector nulo, excluido por hipótesis. La inyectividad de las profundidades evita cobrar dos veces una misma pareja de exponentes puros. El lema `cleared_card` concluye que quedan más de $675N/8$ puntos.

## Los seis casos

El lema `OddCoverShape.mark_table` permite elegir un objetivo simultáneo para cada par de exponentes puros respetando todas las marcas reales. El lema `six_forms` produce una inyección de cinco filas y cuatro columnas en los residuos originales, preservando la separación de las dos ramas módulo 3. La elección de las filas descarta 3 y 9. La de las columnas descarta 5. Una permutación sitúa la columna de 15 en cero. Se permutan las filas dentro de cada rama y las columnas restantes para colocar la marca de 45. Cuando una marca ya quedó fuera se permite una eliminación adicional. Los únicos casos producidos son

$$ (0,2,0), (0,2,1), (1,0,0), (1,0,1), (1,2,1), (0,0,1). $$

Las entradas son la rama de 15 y la fila y columna de 45. Cada forma tiene 16 o 17 celdas activas. En ellas se definen dos conjuntos concretos X e Y de puntos supervivientes en cada dirección. El lema `prepared_window` demuestra que la unión de estos productos es un dominio válido para `plane_bound`. La etapa 0 incluye las franjas de las potencias desde 27, las de las potencias desde 25 y las de sus triples. La etapa 1 añade 135 y la etapa 2 añade 225.

## Cargos y área

En una fila se suman las longitudes de los prefijos horizontales que se le asignaron. En el eje vertical se hace esto en las columnas y en los bloques de rama y columna. El lema `rows_charge` da una suma horizontal estrictamente menor que la mitad de una longitud de celda. Los lemas `cols_charge` y `blocks_charge` dan cada uno una suma vertical estrictamente menor que la cuarta parte de una longitud de celda. Las desigualdades por celda `X_card` e `Y_card` cuentan las contribuciones adicionales de 135 y 225 únicamente en sus celdas respectivas.

## Área después de retirar las franjas

En `Area13.lean`, el lema `window_card` suma las áreas de los productos disjuntos. Cada una de las al menos 16 celdas cumple las siguientes cotas por el recuento de los prefijos eliminados.

| Etapa s | Longitud horizontal | Longitud vertical |
|---|---|---|
| 0 | $2 \#X > 3^{a+1}$ | $2 \#Y > 5^{b+1}$ |
| 1 | $2 \#X > 3^a$ | $2 \#Y > 5^{b+1}$ |
| 2 o más | $2 \#X > 3^a$ | $2 \#Y > 3\cdot 5^b$ |

Al multiplicar estas cotas, cada celda supera estrictamente la dieciseisava parte del presupuesto mixto que debe cubrirse. Por consiguiente, `realized_geometry` demuestra que, para cada tabla inyectiva sin vector nulo, existe una forma normal y una ventana preparada $U$ tal que

$$8\#U> c_s N,\qquad c_0=105,\quad c_1=65,\quad c_s=41 \quad (s\ge 2).$$

La desigualdad es válida para alturas arbitrarias que dominen a la tabla. El lema `free_in_window` utiliza además la cota superior de las demás cajas mixtas para producir un punto libre dentro de la ventana. Se obtiene así reserva positiva para pesos uniformes. Queda pendiente trasladar los pesos específicos y las cotas de los costes de las tablas a las configuraciones de estas ventanas.
